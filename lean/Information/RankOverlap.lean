import Information.RankMark

/-! The weighted overlap as an expectation over positive posterior columns.
    Real.rpow at exponent zero gives one, also at base zero. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (p : Law X) (K : Channel X Y)

def hell (K : Channel X Y) (t : X → ℝ) := ∑ y, ∏ i, ((K i).p y) ^ t i

def sameProduct (K : Channel X Y) (W : Channel X Z) : Channel X (Y × Z) :=
  fun i => (K i).prod (W i)

lemma hell_product (W : Channel X Z) (t : X → ℝ) :
    hell (sameProduct K W) t = hell K t * hell W t := by
  simp only [hell, sameProduct, Info.Law.prod, Fintype.sum_prod_type]
  rw [sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_rpow ((K i).nonneg _) ((W i).nonneg _)

def biasRoot (p : Law X) (u : X → ℝ) (i : X) := u i / p i

lemma post_scale (y : Y) (i : X) :
    (K i).p y = mass p.mass K y * biasRoot p (posterior p.mass K y) i := by
  rw [biasRoot, ← mul_div_assoc, mass_post (source_nn p), mul_div_cancel_left₀ _ (p.pos i).ne']

lemma hell_value (t : X → ℝ) (ht : ∑ i, t i = 1) :
    hell K t = value p K (fun w => ∏ i, (biasRoot p w i)^(t i)) := by
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = ∏ i, ((mass p.mass K y)^(t i) * (biasRoot p (posterior p.mass K y) i)^(t i)) := by
      refine prod_congr rfl fun i _ => ?_
      have hb : 0 ≤ biasRoot p (posterior p.mass K y) i :=
        div_nonneg (div_nonneg (mul_nonneg (source_nn p _) ((K i).nonneg _))
          (mass_nn (source_nn p) _ _)) (source_nn p _)
      rw [post_scale p K y i, mul_rpow (mass_nn (source_nn p) _ _) hb]
    _ = _ := by
      rw [prod_mul_distrib]
      by_cases h : mass p.mass K y = 0
      · obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
          by_contra! hh
          simp [hh] at ht
        rw [h, prod_eq_zero (mem_univ i) (zero_rpow hi), zero_mul]
      rw [← rpow_sum_of_pos (lt_of_le_of_ne (mass_nn (source_nn p) _ _) (Ne.symm h)), ht, rpow_one]

lemma hell_equiv (W : Channel X Z) (h : Equivalent Set.univ K W) (t : X → ℝ)
    (ht : ∑ i, t i = 1) (px : Law X) : hell K t = hell W t := by
  rw [hell_value px K t ht, hell_value px W t ht, value_invariant _ _ _ h]

def grid (L : ℕ) (k : X → ℕ) : X → ℝ := fun i => (k i : ℝ) / L

lemma grid_sum {L : ℕ} (hL : 0 < L) (k : X → ℕ) (hk : ∑ i, k i = L) :
    ∑ i, grid L k i = 1 := by
  unfold grid
  rw [← sum_div, ← Nat.cast_sum, hk, div_self (by positivity)]

def root (L : ℕ) (u : X → ℝ) (i : X) := (u i)^(1/(L:ℝ))

def mon (L : ℕ) (k : X → ℕ) (u : X → ℝ) := ∏ i, (root L u i)^(k i)

lemma hell_grid {L : ℕ} (hL : 0 < L) (k : X → ℕ) (hk : ∑ i, k i = L) :
    hell K (grid L k) * (∏ i, (p i)^grid L k i) = value p K (mon L k) := by
  rw [hell_value p K _ (grid_sum hL k hk), value, value, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hu : 0 ≤ posterior p.mass K y i :=
    div_nonneg (mul_nonneg (source_nn p _) ((K i).nonneg _)) (mass_nn (source_nn p) _ _)
  rw [biasRoot, div_rpow hu (source_nn p _), div_mul_cancel₀ _
    (rpow_pos_of_pos (p.pos _) _).ne', root, ← rpow_mul_natCast hu]
  congr 1
  unfold grid
  ring

end Info.Rank
