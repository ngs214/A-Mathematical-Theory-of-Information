import Information.Four

noncomputable section
open Finset
open scoped Classical
namespace Info.Block

abbrev X (n : ℕ) := Fin n → Pair4
abbrev Y (n : ℕ) := Fin n → Point
variable {n m : ℕ}

def correct (x : X n) (y : Y n) := ∀ i, y i ∈ (x i).val

theorem states (n : ℕ) : Fintype.card (X n) = 6 ^ n := by
  have h : Fintype.card Pair4 = 6 := by decide
  simp [X, Fintype.card_fun, h]

theorem answers (n : ℕ) : Fintype.card (Y n) = 4 ^ n := by
  simp [Y, Point, Fintype.card_fun]

theorem column (y : Y n) : (univ.filter (fun x => correct x y)).card = 3 ^ n := by
  let s (i : Fin n) := univ.filter fun x : Pair4 => y i ∈ x.val
  have he : (univ.filter (fun x => correct x y)) = Fintype.piFinset s := by
    ext x
    simp [Fintype.mem_piFinset, correct, s]
  have hc : ∀ a : Point, (univ.filter (fun x : Pair4 => a ∈ x.val)).card = 3 := by decide
  rw [he, Fintype.card_piFinset]
  simp [s, hc]

theorem row (x : X n) : (univ.filter (correct x)).card = 2 ^ n := by
  have he : (univ.filter (correct x)) = Fintype.piFinset (fun i => (x i).val) := by
    ext y
    simp [Fintype.mem_piFinset, correct]
  rw [he, Fintype.card_piFinset]
  simp [(x _).property, show ∀ i, (x i).val.card = 2 from fun i => (x i).property]

def covered (d : Fin m → Y n) : Finset (X n) :=
  univ.filter fun x => ∃ i, correct x (d i)

def rate (d : Fin m → Y n) : ℝ := (covered d).card / (6:ℝ) ^ n
def S (n m : ℕ) := sSup (Set.range (rate (n := n) (m := m)))

theorem best (n m : ℕ) : ∃ d : Fin m → Y n, rate d = S n m ∧ ∀ e : Fin m → Y n, rate e ≤ rate d := by
  obtain ⟨d, _, h⟩ := exists_max_image univ (rate (n := n) (m := m)) univ_nonempty
  have hg : IsGreatest (Set.range (rate (n := n) (m := m))) (rate d) :=
    ⟨⟨d,rfl⟩, by rintro _ ⟨e,rfl⟩; exact h e (mem_univ _)⟩
  exact ⟨d, hg.csSup_eq.symm, fun e => h e (mem_univ _)⟩

theorem optimal (d : Fin m → Y n) : rate d ≤ S n m := by
  obtain ⟨e,h,k⟩ := best n m
  exact (k d).trans_eq h

def win (e : X n → Fin m) (d : Fin m → Y n) : ℝ :=
  (univ.filter (fun x => correct x (d (e x)))).card / (6:ℝ) ^ n

theorem success (n m : ℕ) (hm : 0 < m) :
    (∃ (e : X n → Fin m) (d : Fin m → Y n), win e d = S n m) ∧
    ∀ (R : Type) [Fintype R] (p : Law R) (e : R → X n → Fin m) (d : R → Fin m → Y n),
      (∑ r, p.p r * win (e r) (d r)) ≤ S n m := by
  constructor
  · obtain ⟨d,hd,_⟩ := best n m
    let e (x : X n) := if h : ∃ i, correct x (d i) then h.choose else (⟨0,hm⟩ : Fin m)
    refine ⟨e,d,?_⟩
    have he : (univ.filter fun x => correct x (d (e x))) = covered d := by
      ext x
      simp only [covered, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨e x,h⟩, fun h => by simp only [e, dif_pos h]; exact h.choose_spec⟩
    unfold win
    rw [he]
    exact hd
  · intro R fR p e d
    apply p.avg_le
    intro r
    apply le_trans _ (optimal (d r))
    unfold win rate
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, e r x, (mem_filter.mp hx).2⟩

theorem unit (n m : ℕ) : S n m ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨d,hd,_⟩ := best n m
  rw [← hd]
  unfold rate
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (card_le_univ (covered d)).trans_eq (states n)

def stepSize (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem step (n m : ℕ) : S n m ≤ S n (m+1) ∧ S n (m+1) ≤ S n m + stepSize n := by
  obtain ⟨d,hd,_⟩ := best n m
  obtain ⟨e,he,_⟩ := best n (m+1)
  constructor
  · let f : Fin (m+1) → Y n := Fin.cons (fun _ => 0) d
    rw [← hd]
    refine le_trans ?_ (optimal f)
    unfold rate
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,i.succ, by simpa [f] using hi⟩
  · let g := fun i : Fin m => e i.succ
    let b := univ.filter fun x => correct x (e 0)
    have hsub : covered e ⊆ covered g ∪ b := by
      intro x hx
      obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
      cases i using Fin.cases with
      | zero => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      | succ i => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,hi⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hb : b.card = 3^n := column _
    rw [hb] at hc
    rw [← he]
    apply le_trans _ (add_le_add (optimal g) (le_refl (stepSize n)))
    unfold rate stepSize
    rw [show (1/2:ℝ) = 3/6 by norm_num, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem upper (n m : ℕ) : S n m ≤ m * stepSize n := by
  induction m with
  | zero =>
    obtain ⟨d,hd,_⟩ := best n 0
    rw [← hd]
    simp [rate, covered]
  | succ m ih =>
    push_cast
    linarith [(step n m).2]

theorem miss (x : X n) (m : ℕ) :
    (univ.filter (fun d : Fin m → Y n => x ∉ covered d)).card = (4^n - 2^n)^m := by
  let w := univ.filter (fun y => ¬correct x y)
  have hw : w = univ \ (univ.filter (correct x)) := by ext; simp [w]
  have he : (univ.filter (fun d : Fin m → Y n => x ∉ covered d)) =
      Fintype.piFinset (fun _ => w) := by
    ext d
    simp [covered, w, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset, hw, card_sdiff (subset_univ _)]
  simp [row, answers]

theorem lower (n m : ℕ) : 1 - (1 - stepSize n)^m ≤ S n m := by
  have count : ∑ d : Fin m → Y n, ((6:ℝ)^n - (covered d).card) = 6^n * (4^n - 2^n)^m := by
    have rowCount : ∀ d : Fin m → Y n, (6:ℝ)^n - (covered d).card =
        ∑ x : X n, if x ∉ covered d then (1:ℝ) else 0 := by
      intro d
      rw [sum_boole]
      have eq : (univ.filter fun x => x ∉ covered d) = univ \ covered d := by ext; simp
      rw [eq, card_sdiff (subset_univ _), Nat.cast_sub (card_le_univ _ |>.trans_eq card_univ.symm), card_univ, states]
      push_cast
      rfl
    simp_rw [rowCount]
    rw [sum_comm]
    simp only [sum_boole, miss, sum_const, card_univ, states, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) n)]
  obtain ⟨d,_,hd⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin m → Y n)))
    (f := fun d => (6:ℝ)^n - (covered d).card)
    (g := fun _ => (6:ℝ)^n * (1-stepSize n)^m) univ_nonempty (by
      rw [count, sum_const, card_univ, nsmul_eq_mul]
      have cd : Fintype.card (Fin m → Y n) = (4^n)^m := by simp [Fintype.card_fun,answers]
      rw [cd]
      push_cast
      have he : (4:ℝ)^n * (1-stepSize n) = 4^n - 2^n := by
        unfold stepSize
        rw [mul_sub, mul_one, ← mul_pow]
        norm_num
      rw [← he, mul_pow]
      exact le_of_eq (by ring))
  apply le_trans _ (optimal d)
  unfold rate
  rw [le_div_iff₀ (by positivity)]
  linarith
end Info.Block
