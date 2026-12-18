import Information.ScaleTag

/-! Balanced finite samples. Minimize the sum of squares of all tail
counts under the aggregate marginal constraints. Exchange two entries
across tuples of positive mass to rule out a count discrepancy ≥ 2. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

variable {X R : Type} [Fintype R]
private def atom (r : R) (a : ℝ) (i : R) := if r = i then a else 0
private theorem atom_sum (r : R) (a : ℝ) : ∑ i, atom r a i = a := by simp [atom]
private theorem atom_avg (r : R) (a : ℝ) (g : R → ℝ) :
    (∑ i, atom r a i * g i) = a * g r := by simp [atom, ite_mul]

theorem perturb (p : Law R) {u v : R} (hu : 0 < p.p u) (hv : 0 < p.p v) (s t : R) :
    ∃ q : Law R, ∃ ε : ℝ, 0 < ε ∧
      ∀ g, avg q g = avg p g + ε * (g s + g t - (g u + g v)) := by
  let ε := min (p.p u) (p.p v) / 2
  have hp : 0 < ε := half_pos (lt_min hu hv)
  let q : Law R := {
    p := fun i => p.p i - atom u ε i - atom v ε i + atom s ε i + atom t ε i
    nonneg := by
      intro i
      have hb (r : R) (hr : 2*ε ≤ p.p r) : atom r ε i ≤ p.p i / 2 := by
        unfold atom
        split
        · next h => rw [← h]; linarith
        · exact div_nonneg (p.nonneg _) (by norm_num)
      have hn (r : R) : 0 ≤ atom r ε i := by unfold atom; split <;> linarith
      have h : 2*ε = min (p.p u) (p.p v) := by unfold ε; ring
      linarith [hb u (h.le.trans (min_le_left _ _)), hb v (h.le.trans (min_le_right _ _)),
        hn s, hn t]
    total := by
      simp only [sum_add_distrib, sum_sub_distrib, atom_sum, p.total]
      ring }
  refine ⟨q, ε, hp, fun g => ?_⟩
  simp only [avg, q, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, atom_avg]
  ring

variable {n : ℕ+}
def count (w : Fin n → X) (φ : X → ℝ) : ℝ := ∑ i, φ (w i)
def wt (d : X → ℕ) (k : ℕ) (x : X) : ℝ := if k ≤ d x then 1 else 0
def tail (d : X → ℕ) (w : Fin n → X) (k : ℕ) : ℕ :=
  (univ.filter fun i => k ≤ d (w i)).card

theorem tail_eq (d : X → ℕ) (w : Fin n → X) (k : ℕ) :
    (tail d w k : ℝ) = count w (wt d k) := by simp [count, wt, tail]

def energy (d : X → ℕ) (K : Finset ℕ) (w : Fin n → X) :=
  ∑ k ∈ K, (tail d w k : ℝ)^2

def replaceAt (w : Fin n → X) (i : Fin n) (x : X) : Fin n → X :=
  fun j => if j = i then x else w j

theorem count_replace (w : Fin n → X) (i : Fin n) (x : X) (φ : X → ℝ) :
    count (replaceAt w i x) φ = count w φ - φ (w i) + φ x := by
  unfold count
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => φ (w j)) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, φ (replaceAt w i x j)) =
      ∑ j ∈ univ.erase i, φ (w j) := by
    apply sum_congr rfl
    intro j hj
    rw [replaceAt, if_neg (mem_erase.mp hj).1]
  rw [h, replaceAt, if_pos rfl]
  ring

theorem improve (d : X → ℕ) (K : Finset ℕ) (u v : Fin n → X) {h : ℕ}
    (hk : h ∈ K) (hs : tail d v h + 1 < tail d u h) :
    ∃ i j, energy d K (replaceAt u i (v j)) + energy d K (replaceAt v j (u i)) <
      energy d K u + energy d K v := by
  have hn : (univ.filter fun i => h ≤ d (u i)).Nonempty :=
    card_pos.mp (lt_trans (Nat.succ_pos _) hs)
  have hm : (univ.filter fun j => d (v j) < h).Nonempty := by
    by_contra! he
    have hv : ∀ j, h ≤ d (v j) := fun j => le_of_not_gt fun hx =>
      he ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hu : tail d u h ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    simp [tail, hv] at hs
    simp only [card_univ, Fintype.card_fin,tail] at hu
    omega
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => d (u i)) hn
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ (fun j => d (v j)) hm
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have he (k : ℕ) (hl : d (v j) < k) (hr : k ≤ d (u i)) :
      (tail d (replaceAt u i (v j)) k : ℝ)^2 + (tail d (replaceAt v j (u i)) k : ℝ)^2 <
        (tail d u k : ℝ)^2 + (tail d v k : ℝ)^2 := by
    have hu : tail d u h ≤ tail d u k := by
      apply card_le_card
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,hr.trans (hmin a ha)⟩
    have hv : tail d v k ≤ tail d v h := by
      apply card_le_card
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun hx => ?_⟩
      exact not_lt_of_ge (hmax a (mem_filter.mpr ⟨mem_univ _,hx⟩)) (hl.trans_le (mem_filter.mp ha).2)
    have hw : (tail d v k : ℝ) + 1 < tail d u k := by
      exact_mod_cast (show tail d v k + 1 < tail d u k from
        (Nat.add_le_add_right hv _).trans_lt (hs.trans_le hu))
    rw [tail_eq, tail_eq, count_replace, count_replace, ← tail_eq, ← tail_eq]
    simp only [wt, if_pos hr, if_neg (not_le_of_gt hl)]
    nlinarith
  refine ⟨i,j,?_⟩
  simp only [energy, ← sum_add_distrib]
  refine sum_lt_sum (fun k _ => ?_) ⟨h,hk,he h hj' hi'⟩
  by_cases hv : k ≤ d (v j)
  · have hu := hv.trans (hj'.le.trans hi')
    rw [tail_eq, tail_eq, count_replace, count_replace, ← tail_eq, ← tail_eq]
    simp [wt,hu,hv]
  by_cases hu : k ≤ d (u i)
  · exact (he k (lt_of_not_ge hv) hu).le
  rw [tail_eq, tail_eq, count_replace, count_replace, ← tail_eq, ← tail_eq]
  simp [wt,hu,hv]

variable [Fintype X]

def Marginal (p : Law X) (q : Law (Fin n → X)) :=
  ∀ φ, avg q (fun w => count w φ) = (n.val : ℝ) * avg p φ

theorem balanced (p : Law X) (d : X → ℕ) (n : ℕ+) (K : Finset ℕ) :
    ∃ q : Law (Fin n → X), Marginal p q ∧
      ∀ u, 0 < q.p u → ∀ v, 0 < q.p v → ∀ k ∈ K, tail d u k ≤ tail d v k + 1 := by
  have h : ∃ q : Law (Fin n → X), Marginal p q := by
    refine ⟨p.map (fun x _ => x), fun φ => ?_⟩
    rw [avg, push_avg, avg, mul_sum]
    apply sum_congr rfl
    intro x _
    simp [count]
    ring
  obtain ⟨q,hq,hm⟩ := min_law (energy d K (n:=n)) (fun φ w => count w φ)
    (fun φ => (n.val : ℝ) * avg p φ) h
  refine ⟨q,hq,fun u hu v hv k hk => ?_⟩
  by_contra! hn
  obtain ⟨i,j,he⟩ := improve d K u v hk hn
  obtain ⟨s,ε,hε,hs⟩ := perturb q hu hv (replaceAt u i (v j)) (replaceAt v j (u i))
  have ha : Marginal p s := by
    intro φ
    rw [hs, hq]
    simp only [count_replace]
    ring
  have hb := hm s ha
  rw [hs] at hb
  exact (not_lt_of_ge hb) (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hε (sub_neg.mpr he)))

theorem ceil_bound (p : Law X) (d : X → ℕ) (n : ℕ+) (K : Finset ℕ) :
    ∃ q : Law (Fin n → X), Marginal p q ∧
      ∀ w, 0 < q.p w → ∀ k ∈ K, tail d w k ≤ ⌈(n.val : ℝ) * avg p (wt d k)⌉₊ := by
  obtain ⟨q,hq,hb⟩ := balanced p d n K
  refine ⟨q,hq,fun w hw k hk => ?_⟩
  by_contra! hn
  let m := ⌈(n.val : ℝ) * avg p (wt d k)⌉₊
  have hle (v : Fin n → X) (_ : v ∈ univ) :
      q.p v * (m : ℝ) ≤ q.p v * count v (wt d k) := by
    rcases (q.nonneg v).eq_or_lt with h|h
    · simp [← h]
    · rw [← tail_eq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Nat.le_of_succ_le_succ (hn.trans_le (hb _ hw _ h k hk)))) h.le
  have hlt : (m : ℝ) < count w (wt d k) := by
    rw [← tail_eq]
    exact Nat.cast_lt.mpr hn
  have hsum := sum_lt_sum hle ⟨w,mem_univ _,mul_lt_mul_of_pos_left hlt hw⟩
  have ht := Nat.le_ceil ((n.val : ℝ) * avg p (wt d k))
  rw [← sum_mul, q.total, one_mul] at hsum
  exact not_lt_of_ge ht (hsum.trans_eq (hq (wt d k)))

end Info.Scale
