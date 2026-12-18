import Information.Agg

noncomputable section
open Filter Topology Real
namespace Info.Agg

structure Job where
  weight : ℝ
  time : ℝ
  nonneg : 0 ≤ weight
  pos : 0 < time

abbrev Jobs := List Job

/-- Start testing at time t. Each candidate pays its weight times completion time. -/
def completion (t : ℝ) : Jobs → ℝ
  | [] => 0
  | x :: A => x.weight * (t + x.time) + completion (t + x.time) A

def odds (x : Job) := x.weight / x.time
def before (x y : Job) := decide (odds y ≤ odds x)
def sorted (A : Jobs) := A.mergeSort before
def C (A : Jobs) := completion 0 (sorted A)
def cross (x y : Job) := min (x.weight * y.time) (y.weight * x.time)

def floorCost : Jobs → ℝ
  | [] => 0
  | x :: A => x.weight * x.time + (A.map (cross x)).sum + floorCost A

theorem shift (t : ℝ) (A : Jobs) :
    completion t A = t * (A.map Job.weight).sum + completion 0 A := by
  induction A generalizing t with
  | nil => simp [completion]
  | cons x A ih =>
    simp only [completion,List.map_cons,List.sum_cons,zero_add]
    rw [ih (t+x.time),ih x.time]
    ring

theorem floor_perm {A B : Jobs} (h : A.Perm B) : floorCost A = floorCost B := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [floorCost,floorCost,ih,(h.map (cross x)).sum_eq]
  | swap x y A =>
    simp only [floorCost,List.map_cons,List.sum_cons]
    have e : cross x y = cross y x := min_comm _ _
    rw [e]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem floor_bound (A : Jobs) : floorCost A ≤ completion 0 A := by
  induction A with
  | nil => exact le_rfl
  | cons x A ih =>
    rw [floorCost,completion,zero_add,shift,add_assoc,mul_comm x.time,← List.sum_map_mul_right]
    exact add_le_add le_rfl (add_le_add (List.sum_le_sum fun y _ => min_le_right _ _) ih)

theorem sort_order (A : Jobs) : (sorted A).Pairwise (fun x y => odds y ≤ odds x) := by
  have tr : ∀ x y z, before x y = true → before y z = true → before x z = true := by
    simp only [before,decide_eq_true_eq]
    exact fun _ _ _ h₁ h₂ => h₂.trans h₁
  have tot : ∀ x y, (before x y || before y x) = true := by
    simp only [before,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [sorted,before,decide_eq_true_eq] using List.sorted_mergeSort tr tot A

theorem floor_achieved {A : Jobs} (h : A.Pairwise (fun x y => odds y ≤ odds x)) :
    floorCost A = completion 0 A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h
    rw [floorCost,completion,zero_add,shift,ih ht,add_assoc,mul_comm x.time,
      ← List.sum_map_mul_right]
    have k : A.map (cross x) = A.map (fun y => y.weight * x.time) := by
      apply List.map_congr_left
      intro y hy
      exact min_eq_right ((div_le_div_iff₀ y.pos x.pos).mp (hd y hy))
    rw [k]

theorem C_floor (A : Jobs) : C A = floorCost A :=
  (floor_achieved (sort_order A)).symm.trans (floor_perm (List.mergeSort_perm A before))

theorem C_min (A : Jobs) :
    IsLeast { c | ∃ B, B.Perm A ∧ completion 0 B = c } (C A) := by
  refine ⟨⟨sorted A,List.mergeSort_perm A before,rfl⟩,?_⟩
  rintro _ ⟨B,h,rfl⟩
  rw [C_floor,← floor_perm h]
  exact floor_bound _

def unitJob (s : ℝ) (hs : 0 ≤ s) : Job := ⟨s,1,hs,one_pos⟩
def price (s : ℝ) (x : Job) := min x.weight (s * x.time)
def curve (A : Jobs) (s : ℝ) := (A.map (price s)).sum

theorem C_cons (x : Job) (A : Jobs) :
    C (x::A) = x.weight * x.time + (A.map (cross x)).sum + C A := by
  rw [C_floor,C_floor,floorCost]

theorem C_extension (A B : Jobs) :
    C (A++B) - C A - C B = (B.map (fun y => y.time * curve A (odds y))).sum := by
  induction B with
  | nil => simp [C_floor,floorCost]
  | cons y B ih =>
    have k : C (A++y::B) = C (y::(A++B)) := by
      rw [C_floor,C_floor]
      exact floor_perm List.perm_middle
    have m : (A.map (cross y)).sum = y.time * curve A (odds y) := by
      rw [curve,← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      rw [cross,price,odds,mul_min_of_nonneg _ _ y.pos.le,← mul_assoc,
        mul_div_cancel₀ _ y.pos.ne',mul_comm y.time x.weight,min_comm]
    rw [k,C_cons y (A++B),C_cons y B,List.map_append,List.sum_append,m,
      List.map_cons,List.sum_cons]
    linarith

theorem C_single (x : Job) : C [x] = x.weight * x.time := by
  simp [C_floor,floorCost]

theorem insertion (A : Jobs) (s : ℝ) (hs : 0 ≤ s) :
    C (A++[unitJob s hs]) - C A - s = curve A s := by
  simpa only [C_single,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,odds,
    unitJob,one_mul,mul_one,div_one,add_zero] using C_extension A [unitJob s hs]

theorem sum_get {α : Type} (A : List α) (f : α → ℝ) :
    (A.map f).sum = ∑ i, f (A.get i) := by
  calc
    _ = ((List.ofFn A.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

def choiceCost (A : Jobs) (s : ℝ) (T : Finset (Fin A.length)) :=
  (∑ i ∈ Tᶜ, (A.get i).weight) + s * ∑ i ∈ T, (A.get i).time

theorem choice_eq (A : Jobs) (s : ℝ) (T : Finset (Fin A.length)) :
    choiceCost A s T = ∑ i, if i ∈ T then s * (A.get i).time else (A.get i).weight := by
  rw [choiceCost,Finset.sum_ite,Finset.mul_sum,add_comm]
  congr 1
  · congr 1
    ext i
    simp
  · congr 1
    ext i
    simp

theorem curve_min (A : Jobs) (s : ℝ) :
    IsLeast (Set.range (choiceCost A s)) (curve A s) := by
  rw [curve,sum_get]
  constructor
  · refine ⟨Finset.univ.filter (fun i => s * (A.get i).time < (A.get i).weight), ?_⟩
    rw [choice_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,price]
    split
    · next h => exact (min_eq_right h.le).symm
    · next h => exact (min_eq_left (le_of_not_gt h)).symm
  · rintro _ ⟨T,rfl⟩
    rw [choice_eq]
    apply Finset.sum_le_sum
    intro i _
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem minimal (A A' : Jobs) :
    (∀ s : ℝ, 0 ≤ s → curve A s = curve A' s) ↔
    ∀ B : Jobs, C (A++B) - C A = C (A'++B) - C A' := by
  constructor
  · intro h B
    have e : B.map (fun y => y.time * curve A (odds y)) =
        B.map (fun y => y.time * curve A' (odds y)) := by
      apply List.map_congr_left
      intro y _
      rw [h (odds y) (div_nonneg y.nonneg y.pos.le)]
    have k := C_extension A B
    rw [e,← C_extension] at k
    linarith
  · intro h s hs
    rw [← insertion _ s hs,← insertion _ s hs,h]

theorem curve_append (A B : Jobs) (s : ℝ) :
    curve (A++B) s = curve A s + curve B s := by simp [curve]

theorem curve_counterexample :
    let x : Job := ⟨2,2,by norm_num,by norm_num⟩
    let y : Job := unitJob 1 zero_le_one
    (∀ s : ℝ, curve [x] s = 2 * min 1 s ∧ curve [y,y] s = 2 * min 1 s) ∧
       C [x] = 4 ∧ C [y,y] = 3 := by
  dsimp only
  constructor
  · intro s
    simp only [curve,price,unitJob,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,mul_one,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    constructor
    · rw [mul_comm s]
    · simpa only [mul_one,two_mul] using
        (mul_min_of_nonneg 1 s (by norm_num : (0:ℝ) ≤ 2))
  · norm_num [C_floor,floorCost,cross,unitJob]

end Info.Agg
