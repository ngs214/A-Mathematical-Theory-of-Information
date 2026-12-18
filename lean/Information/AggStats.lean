import Information.AggAtoms
import Information.AggRound
noncomputable section
open Filter Topology Real
namespace Info.Agg

def tasks (A : Block) := A.map fun x => unitJob x.val x.property.le

def total (A : Block) := (A.map Subtype.val).sum

def top : Block → ℝ
  | [] => 0
  | x::A => max x.val (top A)

theorem top_nn (A : Block) : 0 ≤ top A := by
  cases A with
  | nil => exact le_rfl
  | cons x A => exact x.property.le.trans (le_max_left _ _)

theorem top_append (A B : Block) : top (A++B) = max (top A) (top B) := by
  induction A with
  | nil => simp [top,max_eq_right (top_nn B)]
  | cons x A ih => simp [top,ih,max_assoc]

theorem total_append (A B : Block) : total (A++B) = total A + total B := by simp [total]

theorem top_positive (A : Block) (ha : A ≠ []) : 0 < top A := by
  cases A with
  | nil => contradiction
  | cons x A => exact x.property.trans_le (le_max_left _ _)

theorem total_nn (A : Block) : 0 ≤ total A := by
  induction A with
  | nil => exact le_rfl
  | cons x A ih => exact add_nonneg x.property.le ih

theorem total_positive (A : Block) (ha : A ≠ []) : 0 < total A := by
  cases A with
  | nil => contradiction
  | cons x A => exact add_pos_of_pos_of_nonneg x.property (total_nn A)

theorem initial (A : Block) :
    derivWithin (curve (tasks A)) (Set.Ioi 0) 0 = (A.length : ℝ) := by
  rw [(slopes (tasks A) 0).2.derivWithin (uniqueDiffWithinAt_Ioi _)]
  induction A with
  | nil => simp [tasks,slopeR,moment]
  | cons x A ih =>
    simp only [tasks,slopeR,moment,List.map_cons,List.sum_cons,unitJob,odds,div_one,
      if_pos x.property,one_mul,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [ih,add_comm]

theorem price_limit (A : Block) {s : ℝ} (hs : 0 ≤ s) :
    curve (tasks A) s ≤ total A ∧ (curve (tasks A) s = total A ↔ top A ≤ s) := by
  induction A with
  | nil => simp [curve,tasks,top,total,hs]
  | cons x A ih =>
    change min x.val (s*1) + curve (tasks A) s ≤ x.val + total A ∧
      (min x.val (s*1) + curve (tasks A) s = x.val + total A ↔ max x.val (top A) ≤ s)
    rw [mul_one,max_le_iff]
    refine ⟨add_le_add (min_le_left _ _) ih.1,?_,fun h => by rw [min_eq_left h.1,ih.2.mpr h.2]⟩
    intro e
    have h : x.val ≤ s := by linarith [ih.1,min_le_right x.val s]
    rw [min_eq_left h] at e
    exact ⟨h,ih.2.mp (add_left_cancel e)⟩

theorem full (A : Block) :
    Tendsto (curve (tasks A)) atTop (𝓝 (total A)) ∧
    IsLeast {s : ℝ | 0 ≤ s ∧ curve (tasks A) s = total A} (top A) := by
  refine ⟨?_,⟨⟨top_nn A,(price_limit A (top_nn A)).2.mpr le_rfl⟩,?_⟩⟩
  · apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (top A)] with s hs
    exact ((price_limit _ ((top_nn A).trans hs)).2.mpr hs).symm
  · exact fun _ h => (price_limit A h.1).2.mp h.2

def logScore (g : Block → ℝ) (A : Block) := logb 2 (g A)

theorem logB {g : Block → ℝ} (hp : ∀ A, A ≠ [] → 0 < g A)
    (h : ∀ A B C D, ∀ r : ℝ, 0 ≤ r → g C ≤ r*g A → g D ≤ r*g B →
      g (C++D) ≤ r*g (A++B)) : AxB (logScore g) := by
  apply upper_iff.mp
  intro A B C D ha hb hc hd r h₁ h₂
  have aux (X Y : Block) (hx : X ≠ []) (hy : Y ≠ []) :
      logScore g X - logScore g Y ≤ r ↔ g X ≤ (2:ℝ)^r * g Y := by
    rw [logScore,logScore,← logb_div (hp X hx).ne' (hp Y hy).ne',
      logb_le_iff_le_rpow (by norm_num) (div_pos (hp _ hx) (hp _ hy)),
      div_le_iff₀ (hp Y hy)]
  exact (aux _ _ (by simp [hc]) (by simp [ha])).mpr (h _ _ _ _ _ (by positivity)
    ((aux _ _ hc ha).mp h₁) ((aux _ _ hd hb).mp h₂))

theorem logA {g : Block → ℝ} (h : ∀ x : W, g [x] = x.val) : AxA (logScore g) := by
  have hn : logScore g [unit] = 0 := by rw [logScore,h]; simp [unit]
  apply (axA_iff hn).mpr
  intro x
  simp only [a,logScore,h,two,logb_self_eq_one (by norm_num : (1:ℝ)<2),one_mul]

theorem max_axioms : AxA (logScore top) ∧ AxB (logScore top) := by
  refine ⟨logA (fun x => max_eq_left x.property.le),logB top_positive ?_⟩
  intro A B C D r hr h k
  rw [top_append,top_append,mul_max_of_nonneg _ _ hr]
  exact max_le_max h k

theorem total_axioms : AxA (logScore total) ∧ AxB (logScore total) := by
  refine ⟨logA (fun x => by simp [total]),logB total_positive ?_⟩
  intro A B C D r hr h k
  rw [total_append,total_append,mul_add]
  exact add_le_add h k

def count (A : Block) := (A.length:ℝ)

theorem count_axioms : AxA (logScore count) ∧ AxB (logScore count) := by
  constructor
  · apply (axA_iff (by simp [logScore,count])).mpr
    intro x
    simp [logScore,count,a]
  apply logB
  · intro A ha
    exact Nat.cast_pos.mpr (List.length_pos_iff.mpr ha)
  intro A B C D r hr h k
  simpa [count,mul_add] using add_le_add h k

def meanWeight (A : Block) := total A / count A

theorem sameLength {A B : Block} (ha : A ≠ []) (hb : B ≠ []) (he : A.length = B.length) :
    logScore meanWeight A - logScore meanWeight B = logScore total A - logScore total B := by
  have h : count A = count B := congrArg Nat.cast he
  have k : count B ≠ 0 := (Nat.cast_pos.mpr (List.length_pos_iff.mpr hb)).ne'
  rw [logScore,logScore,meanWeight,meanWeight,h,
    logb_div (total_positive A ha).ne' k,logb_div (total_positive B hb).ne' k,
    logScore,logScore]
  ring

theorem mean_stability (A B C D : Block) (ha : A ≠ []) (hb : B ≠ [])
    (hc : C ≠ []) (hd : D ≠ []) (he : A.length = C.length) (hk : B.length = D.length) :
    let F := logScore meanWeight
    F (C++D) - F (A++B) ∈ Set.Icc (min (F C - F A) (F D - F B))
      (max (F C - F A) (F D - F B)) := by
  dsimp only
  rw [sameLength hc ha he.symm,sameLength hd hb hk.symm,
    sameLength (A := C++D) (B := A++B) (by simp [hc]) (by simp [ha]) (by simp [he,hk])]
  exact total_axioms.2 A B C D ha hb hc hd

theorem means :
    logScore meanWeight [unit] = logScore meanWeight [unit,unit] ∧
    meanWeight [unit,two] = 3/2 ∧ meanWeight [unit,unit,two] = 4/3 ∧
    ¬ AxB (logScore meanWeight) := by
  have he : logScore meanWeight [unit] = logScore meanWeight [unit,unit] := by
    norm_num [logScore,meanWeight,count,total,unit]
  have hx : meanWeight [unit,two] = 3/2 := by norm_num [meanWeight,count,total,unit,two]
  have hy : meanWeight [unit,unit,two] = 4/3 := by norm_num [meanWeight,count,total,unit,two]
  refine ⟨he,hx,hy,?_⟩
  intro h
  have k := h.order _ _ (by simp) (by simp) he.le [] [two]
  change logb 2 (meanWeight [unit,two]) ≤ logb 2 (meanWeight [unit,unit,two]) at k
  rw [hx,hy] at k
  exact not_le_of_gt (logb_lt_logb (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<4/3) (by norm_num : (4:ℝ)/3<3/2)) k

theorem mult_S {F : Score} (hn : F [unit] = 0) (ha : AxA F) (hb : AxB F)
    {A B : Block} (hA : A ≠ []) (hB : B ≠ []) :
    S F (blockTensor A B) = S F A * S F B := by
  rw [S,S,S,hb.tensor hn ha hA hB,add_div,rpow_add (by norm_num)]

end Info.Agg
