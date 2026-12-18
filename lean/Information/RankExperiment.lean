import Information.RankAll
import Information.TablesLoss

/-! C3. Recovering finite experiments. Null columns are kept with arbitrary
    posterior representatives and contribute weight zero. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (p : Law X) (K : Channel X Y) (W : Channel X Z)

def posteriorLaw (v : X → ℝ) :=
  ∑ y, if posterior p.mass K y = v then mass p.mass K y else 0

def value (f : (X → ℝ) → ℝ) := ∑ y, mass p.mass K y * f (posterior p.mass K y)

lemma source_nn (x : X) : 0 ≤ p x := (p.pos x).le

lemma value_indicator (v : X → ℝ) :
    posteriorLaw p K v = value p K (fun w => if w = v then 1 else 0) := by
  simp [value, posteriorLaw, mul_ite]

lemma value_invariant (h : Equivalent Set.univ K W) (f : (X → ℝ) → ℝ) :
    value p K f = value p W f := by
  have hs : Equivalent {x | 0 < p x} K W :=
    ⟨h.1.mono (Set.subset_univ _), h.2.mono (Set.subset_univ _)⟩
  have he := le_antisymm (score_mono (source_nn p) hs.2) (score_mono (source_nn p) hs.1)
  obtain ⟨D,hD⟩ := hs.1
  calc
    _ = ∑ y, ∑ z, mass p.mass K y * (D y).p z * f (posterior p.mass K y) := by
      simp only [← sum_mul, ← mul_sum, Info.Law.total, mul_one, value]
    _ = ∑ y, ∑ z, mass p.mass K y * (D y).p z * f (posterior p.mass W z) := by
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rcases (mul_nonneg (mass_nn (source_nn p) K y) ((D y).nonneg z)).eq_or_lt with e|e
      · rw [← e, zero_mul, zero_mul]
      · rw [show posterior p.mass K y = posterior p.mass W z from
          funext fun x => posterior_equal (source_nn p) hD he x y z e]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, mass_transfer (source_nn p) hD, value]

lemma law_invariant (h : Equivalent Set.univ K W) : posteriorLaw p K = posteriorLaw p W := by
  funext v
  rw [value_indicator, value_indicator, value_invariant p K W h]

lemma value_congr (he : posteriorLaw p K = posteriorLaw p W) (f : (X → ℝ) → ℝ) :
    value p K f = value p W f := by
  let S := univ.image (posterior p.mass K) ∪ univ.image (posterior p.mass W)
  have split (B : Type) [Fintype B] (T : Channel X B)
      (h : ∀ b, posterior p.mass T b ∈ S) :
      value p T f = ∑ v ∈ S, posteriorLaw p T v * f v := by
    simp only [posteriorLaw, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp [value, h]
  rw [split Y K (fun y => mem_union_left _ (mem_image_of_mem _ (mem_univ y))),
    split Z W (fun z => mem_union_right _ (mem_image_of_mem _ (mem_univ z))), he]

def resolve (x₀ : X) (v : X → ℝ) : Info.Law Z :=
  if hz : posteriorLaw p W v = 0 then W x₀ else
    ⟨fun z => (if posterior p.mass W z = v then mass p.mass W z else 0) / posteriorLaw p W v,
      fun z => div_nonneg (by split; exact mass_nn (source_nn p) _ _; exact le_rfl)
        (sum_nonneg fun i _ => by split; exact mass_nn (source_nn p) _ _; exact le_rfl),
      by rw [← sum_div]; exact div_self hz⟩

lemma resolve_column (x₀ x : X) (z : Z) :
    value p W (fun v => v x * (resolve p W x₀ v).p z) = p x * (W x).p z := by
  let r := posterior p.mass W z
  have hh (y : Z) : mass p.mass W y ≤ posteriorLaw p W (posterior p.mass W y) := by
    have h := single_le_sum (s:=univ) (f:=fun i =>
      if posterior p.mass W i = posterior p.mass W y then mass p.mass W i else 0)
      (fun i _ => by dsimp only; split; exact mass_nn (source_nn p) _ _; exact le_rfl) (mem_univ y)
    simpa [posteriorLaw] using h
  have hcol : value p W (fun v => v x * (resolve p W x₀ v).p z) =
      posteriorLaw p W r * (r x * (resolve p W x₀ r).p z) := by
    rw [value, posteriorLaw, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : posterior p.mass W y = r
    · simp [h]
    simp only [if_neg h, zero_mul]
    by_cases hz : posteriorLaw p W (posterior p.mass W y) = 0
    · rw [le_antisymm ((hh y).trans_eq hz) (mass_nn (source_nn p) _ _), zero_mul]
    simp [resolve, hz, show posterior p.mass W z ≠ posterior p.mass W y from Ne.symm h]
  rw [hcol, ← mass_post (source_nn p)]
  by_cases hz : posteriorLaw p W r = 0
  · rw [hz, le_antisymm ((hh z).trans_eq hz) (mass_nn (source_nn p) _ _), zero_mul, zero_mul]
  simp only [resolve, dif_neg hz, if_pos (show posterior p.mass W z = r by rfl)]
  change _ = mass p.mass W z * r x
  field_simp
  ring

lemma supplies_of_same (he : posteriorLaw p K = posteriorLaw p W) :
    Supplies Set.univ K W := by
  obtain ⟨x₀⟩ := p.nonempty
  refine ⟨fun y => resolve p W x₀ (posterior p.mass K y), fun x _ z => ?_⟩
  apply mul_left_cancel₀ (p.pos x).ne'
  rw [← resolve_column p W x₀ x z, ← value_congr p K W he, value, mul_sum]
  exact sum_congr rfl fun y _ => by
    rw [← mul_assoc, mass_post (source_nn p), mul_assoc]

theorem experiment_recovery : Equivalent Set.univ K W ↔ posteriorLaw p K = posteriorLaw p W :=
  ⟨law_invariant p K W, fun h => ⟨supplies_of_same p K W h, supplies_of_same p W K h.symm⟩⟩

end Info.Rank
