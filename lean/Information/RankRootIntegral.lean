import Information.RankRootMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Literal finite Borel measure for the normalized root construction
    and the identities in observations.tex 228–238. -/
noncomputable section
namespace Info.Rank.Rays
open Finset Real Info.Tables MeasureTheory
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L m : ℕ}
variable (p : Law X) (K : Channel X Y) (W : Channel X Z)

lemma l1_abs (L : ℕ) (y : Col p K) : l1 p K L y = ∑ i, |u p K L y i| := by
  exact sum_congr rfl fun i _ => (abs_of_nonneg (u_nn p K L y i)).symm

lemma mono_omit (k : X → ℕ) (a : X → ℝ) :
    mono k a = ∏ i ∈ univ.filter (fun i => k i ≠ 0), a i ^ k i := by
  symm
  refine prod_subset (filter_subset _ _) fun i hi ni => ?_
  have h : k i = 0 := by simpa [hi] using ni
  rw [h,pow_zero]

def law (L : ℕ) : Measure (X → ℝ) :=
  ∑ y, ENNReal.ofReal (weight p K L y) • Measure.dirac (theta p K L y)

theorem integral_eq (L : ℕ) (f : (X → ℝ) → ℝ) :
    (∫ a, f a ∂law p K L) = integral p K L f := by
  unfold law
  rw [integral_finset_sum_measure (fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (weight_pos p K L y).le, smul_eq_mul]

lemma law_apply (L : ℕ) (s : Set (X → ℝ)) :
    law p K L s = ENNReal.ofReal (integral p K L (fun a => if a ∈ s then 1 else 0)) := by
  rw [law,Measure.finset_sum_apply,integral,ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun y _ => ?_
    by_cases hy : theta p K L y ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,smul_eq_mul,hy]
  · intro y _
    exact mul_nonneg (weight_pos _ _ _ _).le (by split <;> simp)

instance law_finite (L : ℕ) : IsFiniteMeasure (law p K L) :=
  ⟨by rw [law_apply];exact ENNReal.ofReal_lt_top⟩

lemma law_singleton (L : ℕ) (a : X → ℝ) : (law p K L).real {a} = gamma p K L a := by
  rw [Measure.real_def,law_apply,ENNReal.toReal_ofReal]
  · simp [integral,gamma]
  · refine sum_nonneg fun y _ => mul_nonneg (weight_pos _ _ _ _).le ?_
    dsimp only
    split <;> simp

theorem hell_moment (hL : 0 < L) (k : X → ℕ) (hk : ∑ i, k i = L) :
    hell K (grid L k) = ∑ y, mono k (u p K L y) ∧
    (∑ y, mono k (u p K L y)) = ∫ a, mono k a ∂law p K L := by
  rw [integral_eq,← hell_integral p K hL k hk,hell_roots p K hL k hk]
  exact ⟨rfl,rfl⟩

theorem low_integral (hL : 0 < L) (he : GridEq K W L) (k : X → ℕ) (hk : ∑ i, k i ≤ L) :
    (∫ a, mono k a ∂law p K L) = ∫ a, mono k a ∂law p W L := by
  rw [integral_eq,integral_eq,lower_moment p K W hL he k hk]

theorem proj_integral (hL : 0 < L) (he : GridEq K W L) (v : X → ℝ) (j : ℕ) (hj : j ≤ L) :
    (∫ a, (proj v a)^j ∂law p K L) = ∫ a, (proj v a)^j ∂law p W L := by
  rw [integral_eq,integral_eq,projected_moment p K W hL he v j hj]

theorem law_equal (hm : 0 < m) (hK : directionsLe K m) (hW : directionsLe W m)
    (he : GridEq K W (2*m-1)) : law p K (2*m-1) = law p W (2*m-1) := by
  let L := 2*m-1
  let S := supp p K L ∪ supp p W L
  have hg := gamma_equal p K W (by omega) he
    ((combined_support p K W _ hK hW).trans (by omega))
  ext s _
  rw [law_apply,law_apply,integral_on p K L S subset_union_left,
    integral_on p W L S subset_union_right,hg]

theorem column_formula (hL : 0 < L) (y : Col p K) (i : X) :
    (law p K L).real {theta p K L y} * theta p K L y i ^ L = (compactChannel p K i).p y := by
  rw [law_singleton,recover_column p K hL]


theorem support_iff (hL : 0 < L) (a : X → ℝ) :
    a ∈ supp p K L ↔ ∀ s : Set (X → ℝ), IsOpen s → a ∈ s → 0 < law p K L s := by
  constructor
  · intro ha s _ has
    have ht : 0 < (law p K L).real {a} := by
      rw [law_singleton]
      exact (atom_pos_iff p K hL a).mpr ha
    exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp ht).1
      (measure_mono (Set.singleton_subset_iff.mpr has))
  intro h
  by_contra ha
  have hp := h (↑(supp p K L))ᶜ (supp p K L).finite_toSet.isClosed.isOpen_compl ha
  have hz (y : Col p K) : theta p K L y ∈ supp p K L := mem_image_of_mem _ (mem_univ y)
  simp [law_apply,integral,hz] at hp

theorem merged_from_grid [Nonempty X] (A B : Info.Bayes.Exp X) (hm : 0 < m)
    (hA : directionsLe A.W m) (hB : directionsLe B.W m)
    (he : GridEq A.W B.W (2*m-1)) :
    ∃ e : (merged A).Y ≃ (merged B).Y, ∀ y i,
      ((merged A).W i).p y = ((merged B).W i).p (e y) :=
  grid_columns (full X) A.W B.W hm hA hB he

end Info.Rank.Rays
