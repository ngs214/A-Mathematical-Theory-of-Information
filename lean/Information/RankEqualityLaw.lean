import Information.RankPenultimate

/-! L3, equality at N = 1, stated as a proportionality of *masses*. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Y : Type} [Fintype I] [Fintype Y] {r : ℝ} {d : ℕ}

def dropOne : I × Fin 1 ≃ I :=
  ⟨Prod.fst, fun i => (i,0), fun _ => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩

def oneOrder (a : Law I) (hr : -1 < r) : Sorted (priority (share a r) 1) where
  ord := relabel dropOne (sort a.mass).ord
  sorted := by
    intro x y h
    apply (power_priority_iff a Nat.zero_lt_one hr _ _).mpr
    simp only [Law.pair, single_mass, mul_one]
    exact (sort a.mass).sorted h

def powerLaw (a : Law I) (r : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ i, a i = c * G a i ^ (-(1+r))

lemma power_norm (a : Law I) (hr : -1 < r) (hl : powerLaw a r) (i : I) :
    share a r i = 1 / G a i / h (Fintype.card I) := by
  obtain ⟨c,hc,he⟩ := hl
  have hp (j : I) : (a j) ^ (1 / (1+r)) = c^(1 / (1+r)) * (1 / G a j) := by
    rw [he, mul_rpow hc.le (by exact (rpow_pos_of_pos (Sorted.pos _ _) _).le),
      ← rpow_mul (Sorted.pos _ _).le, neg_mul, mul_one_div_cancel (by linarith : 1+r ≠ 0),
      rpow_neg_one, one_div, one_div]
  simp only [share, normalize, hp, ← mul_sum]
  rw [(sort a.mass).reciprocal]
  exact mul_div_mul_left _ _ (rpow_pos_of_pos hc _).ne'

lemma fac_powerLaw (a : Law I) (hr : -1 < r) :
    (∀ x, fac (share a r) (oneOrder a hr) x = h (d*1) / h 1) ↔
      Fintype.card I = d ∧ powerLaw a r := by
  have he (i : I) (j : Fin 1) :
      fac (share a r) (oneOrder a hr) (i,j) = 1 / share a r i / G a i := by
    change idx j / share a r i / G a i = _
    rw [Subsingleton.elim j 0]
    simp [idx]
  have hh : 0 < h (Fintype.card I) := h_pos (Fintype.card_pos_iff.mpr a.nonempty)
  constructor
  · intro hc
    have hd := fac_full _ Nat.zero_lt_one _ hc
    subst d
    refine ⟨rfl,V a r * (h (Fintype.card I))^(-(1+r)),
      mul_pos (V_pos a r) (rpow_pos_of_pos hh _),fun i => ?_⟩
    have hi := hc (i,0)
    rw [he, Nat.mul_one, h_one, div_one] at hi
    have hg := (sort a.mass).pos i
    have hq := (share a r).pos i
    have hgi : 0 < G a i := hg
    have hq' : share a r i = (h (Fintype.card I) * G a i)⁻¹ := by
      field_simp at hi ⊢
      linarith
    rw [share_scale a hr, hq', inv_rpow (by positivity), ← rpow_neg (by positivity),
      mul_rpow hh.le hgi.le, mul_assoc]
  · rintro ⟨rfl,hl⟩ ⟨i,j⟩
    rw [he, power_norm a hr hl, Nat.mul_one, h_one, div_one]
    have hg : 0 < G a i := (sort a.mass).pos i
    field_simp

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem harmonic_equality (hr : -1 < r) (hd : ∀ y, Fintype.card (F y) ≤ d) :
    arimoto P A r - condCost P A r = logb 2 (h d) ↔
      ∀ y, Fintype.card (F y) = d ∧ powerLaw (A y) r := by
  have he := (gap_eq P A Nat.zero_lt_one hr hd (fun y => oneOrder (A y) hr)).trans
    (forall_congr' fun y => fac_powerLaw (A y) hr)
  simpa [increment_single, h_one] using he

end Info.Rank
