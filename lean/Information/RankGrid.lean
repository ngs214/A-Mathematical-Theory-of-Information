import Information.RankOverlap

/-! Homogeneous grid separation. Each step kills one unwanted ray by a
    linear form in the L-th roots. The final padding monomial has full degree. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L m : ℕ}

lemma root_pow (hL : 0 < L) {u : X → ℝ} (hu : simplex u) (i : X) :
    (root L u i)^L = u i := by
  rw [root, ← rpow_mul_natCast (hu.1 _), one_div, inv_mul_cancel₀ (by positivity), rpow_one]

lemma distinct_root (hL : 0 < L) {u w : X → ℝ} (hu : simplex u) (hw : simplex w)
    (hne : w ≠ u) :
    ∃ i j, root L w i * root L u j ≠ root L w j * root L u i := by
  by_contra! h
  apply hne
  funext i
  have he (j : X) : w i * u j = w j * u i := by
    have h' := congrArg (fun z => z^L) (h i j)
    simpa only [mul_pow,root_pow hL hu, root_pow hL hw] using h'
  have hs := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => he j)
  rw [← mul_sum, ← sum_mul, hu.2, hw.2, one_mul, mul_one] at hs
  exact hs

def raiseDeg (k : X → ℕ) (i : X) (j : X) := k j + if j=i then 1 else 0

lemma raise_sum (k : X → ℕ) (i : X) : ∑ j, raiseDeg k i j = ∑ j, k j + 1 := by
  simp [raiseDeg,sum_add_distrib]

lemma raise_mon (k : X → ℕ) (i : X) (u : X → ℝ) :
    mon L (raiseDeg k i) u = mon L k u * root L u i := by
  simp only [mon, raiseDeg, pow_add, prod_mul_distrib]
  simp

lemma homogeneous_zero (hL : 0 < L) (u : X → ℝ) (hu : simplex u)
    (S : Finset (X → ℝ)) (hne : u ∉ S) (hs : ∀ w ∈ S, simplex w)
    (c : (X → ℝ) → ℝ) (n : ℕ) (hn : S.card ≤ n)
    (h : ∀ k : X → ℕ, ∑ i, k i = n → ∑ w ∈ insert u S, c w * mon L k w = 0) :
    c u = 0 := by
  induction S using Finset.induction_on generalizing c n with
  | empty =>
    obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
      by_contra! h0
      have he := sum_eq_zero (s:=univ) (f:=u) (fun j _ => le_antisymm (h0 j) (hu.1 j))
      linarith [hu.2]
    have hh := h (fun j => if j=i then n else 0) (by simp)
    simp only [mon,insert_empty_eq,sum_singleton] at hh
    have hp : 0 < ∏ j, root L u j ^ (if j=i then n else 0) := by
      apply prod_pos
      intro j _
      split
      · subst j
        unfold root
        positivity
      · simp
    exact (mul_eq_zero.mp hh).resolve_right hp.ne'
  | @insert w S hw ih =>
    rw [card_insert_of_not_mem hw] at hn
    have hw' := hs w (mem_insert_self _ _)
    have hwu : w ≠ u := fun e => hne (e ▸ mem_insert_self w S)
    obtain ⟨i,j,hij⟩ := distinct_root hL hu hw' hwu
    let c' := fun t => c t * (root L w i * root L t j - root L w j * root L t i)
    have he : c' u = 0 := by
      refine ih (fun e => hne (mem_insert_of_mem e)) (fun t ht => hs _ (mem_insert_of_mem ht))
        c' (n-1) (by omega) ?_
      intro k hk
      have he' : ∑ t ∈ insert u (insert w S), c' t * mon L k t = 0 := by
        calc
          _ = root L w i * (∑ t ∈ insert u (insert w S), c t * mon L (raiseDeg k j) t) -
              root L w j * (∑ t ∈ insert u (insert w S), c t * mon L (raiseDeg k i) t) := by
            rw [mul_sum,mul_sum,← sum_sub_distrib]
            refine sum_congr rfl fun t _ => ?_
            rw [raise_mon,raise_mon]
            unfold c'
            ring
          _ = 0 := by rw [h _ (by rw [raise_sum]; omega),h _ (by rw [raise_sum]; omega)]; ring
      have hz : c' w = 0 := by unfold c'; ring
      rw [insert_comm, sum_insert (by simp [hw,hwu]), hz, zero_mul, zero_add] at he'
      exact he'
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hij)

variable (p : Law X) (K : Channel X Y) (W : Channel X Z)

theorem grid_recovery (hL : 0 < L) (hs : (suppPost p K ∪ suppPost p W).card ≤ L+1)
    (he : ∀ k : X → ℕ, ∑ i, k i = L → hell K (grid L k) = hell W (grid L k)) :
    Equivalent Set.univ K W := by
  apply (experiment_recovery p K W).mpr
  funext u
  let S := suppPost p K ∪ suppPost p W
  have hK : suppPost p K ⊆ S := subset_union_left
  have hW : suppPost p W ⊆ S := subset_union_right
  by_cases hu : u ∈ S
  · have ht : ∀ w ∈ S, simplex w := by
      intro w hw
      rcases mem_union.mp hw with h|h <;> exact (mem_filter.mp h).2
    apply sub_eq_zero.mp
    have hc : (S.erase u).card ≤ L := by
      rw [card_erase_of_mem hu]
      change S.card ≤ L+1 at hs
      omega
    refine homogeneous_zero hL u (ht u hu) (S.erase u) (by simp)
      (fun w h => ht w (mem_erase.mp h).2) (fun w => posteriorLaw p K w - posteriorLaw p W w)
      L hc ?_
    intro k hk
    rw [insert_erase hu]
    simp only [sub_mul, sum_sub_distrib]
    rw [← value_on p K S hK (mon L k), ← value_on p W S hW (mon L k), ← hell_grid p K hL k hk,
      ← hell_grid p W hL k hk, he k hk, sub_self]
  rw [outside_supp p K u (fun h => hu (hK h)), outside_supp p W u (fun h => hu (hW h))]

theorem hellinger_grid (hm : 0 < m) (hK : (suppPost p K).card ≤ m) (hW : (suppPost p W).card ≤ m) :
    Equivalent Set.univ K W ↔ ∀ k : X → ℕ, ∑ i, k i = 2*m-1 →
      hell K (grid (2*m-1) k) = hell W (grid (2*m-1) k) := by
  have hL : 0 < 2*m-1 := by omega
  exact ⟨fun h k hk => hell_equiv K W h _ (grid_sum hL k hk) p,
    grid_recovery p K W hL ((card_union_le _ _).trans (by omega))⟩

end Info.Rank
