import Information.ScaleSummable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.MeasureSpace

noncomputable section
open Real Filter Topology MeasureTheory
open scoped Classical
namespace Info.Scale
variable {A : SeriesChan} {P : Priors A} {Ω : Type*} [MeasurableSpace Ω]

/-- Joint realization of all blocks, with no independence requirement. -/
def coupled (P : Priors A) (μ : Measure Ω)
    (X : ∀ n, Ω → (A n).X) (Y : ∀ n, Ω → (A n).Y) : Prop :=
  ∀ n (E : (A n).X → (A n).Y → Prop),
    μ {ω | E (X n ω) (Y n ω)} = ENNReal.ofReal (chance (A n) (P n) E)

theorem ae_log_gap {T U : Stat} (hp : summableGaps T U P) {μ : Measure Ω}
    {X : ∀ n, Ω → (A n).X} {Y : ∀ n, Ω → (A n).Y} (hc : coupled P μ X Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (bits (T (A n) (P n) (X n ω) (Y n ω)) -
      bits (U (A n) (P n) (X n ω) (Y n ω))) / n) atTop (𝓝 0) := by
  let f (n : ℕ) (x : (A n).X) (y : (A n).Y) :=
    bits (T (A n) (P n) x y) - bits (U (A n) (P n) x y)
  have h (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |f n (X n ω) (Y n ω)| ≤ (n:ℝ)*(1/((k:ℝ)+1)) := by
    let ε := 1/((k:ℝ)+1)
    let s (n : ℕ) := {ω | (n:ℝ)*ε < |f n (X n ω) (Y n ω)|}
    have hm (n : ℕ) : μ (s n) = ENNReal.ofReal
        (disagreement T U (A n) (P n) ((n:ℝ)*ε)) :=
      hc n (fun x y => (n:ℝ)*ε < |f n x y|)
    have hs : ∑' n, μ (s n) ≠ ⊤ := by
      simp only [hm,disagreement]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (chance_unit _ _ _).1)
        (hp ε (by unfold ε; positivity))]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_not_mem hs).mono fun ω hω =>
      hω.mono fun n hn => le_of_not_gt hn
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := (gap_decay.eventually (gt_mem_nhds hδ)).exists
  filter_upwards [hω k,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  rw [mul_comm] at hn
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hn')).mpr hn).trans_lt hk

theorem same_prior_ae (τ : Tie) (hp : exponentialSupport P ∨ mildSupport P)
    {μ : Measure Ω} {X : ∀ n, Ω → (A n).X} {Y : ∀ n, Ω → (A n).Y}
    (hc : coupled P μ X Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (bits (rankRatio τ (A n) (P n) (X n ω) (Y n ω)) -
      bits (likelihood (A n) (P n) (X n ω) (Y n ω))) / n) atTop (𝓝 0) :=
  ae_log_gap (support_errors τ hp) hc

end Info.Scale
