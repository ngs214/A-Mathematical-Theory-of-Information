import Information.ScoreThreshold
import Information.TablesConverse
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Info
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {R : Type} [Fintype R]

def drawLaw (r : Ω → R) (hm : ∀ i, MeasurableSet {w | r w = i}) : Law R where
  p i := μ.real {w | r w = i}
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have eq : (⋃ i, {w | r w = i}) = Set.univ := by ext; simp
    have he : Pairwise (Function.onFun Disjoint (fun i => {w | r w = i})) :=
      fun _ _ hn => Set.disjoint_left.mpr fun _ ha hb => hn (Eq.trans (Eq.symm ha) hb)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _),← tsum_fintype,
      ← measure_iUnion he hm,eq,measure_univ,ENNReal.toReal_one]

theorem common_seed {T : Type*} (r : Ω → R) (hm : ∀ i, MeasurableSet {w | r w = i})
    (err : T → R → ℝ) (hn : ∀ t i, 0 ≤ err t i)
    (h : ∀ t, ∑ i, μ.real {w | r w = i} * err t i = 0) :
    ∃ w, ∀ t, err t (r w) = 0 := by
  obtain ⟨i,hi⟩ := Tables.some_pos (drawLaw μ r hm)
  have ex : ∃ w, r w = i := by
    by_contra! hf
    have e : {w | r w = i} = ∅ := by ext; simp [hf]
    simp [drawLaw,e,Measure.real_def] at hi
  obtain ⟨w,hw⟩ := ex
  refine ⟨w,fun t => ?_⟩
  rw [hw]
  have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg ((drawLaw μ r hm).nonneg j)
    (hn t j))).mp (h t) i (mem_univ _)
  exact (mul_eq_zero.mp eq).resolve_left hi.ne'

theorem draw_sim {I Y S Z : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
    (A : Channel I Y) (B : Channel S Z) (r : Ω → Rule I Y S Z)
    (hm : ∀ i, MeasurableSet {w | r w = i})
    (h : ∀ s z, (B s).p z = ∑ i, μ.real {w | r w = i} * (play A i s).p z) : Sim A B :=
  (sim_mix A B).mpr ⟨drawLaw μ r hm,h⟩
end Info
