import Information.ScoreWindow
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Score

/-- L10 remains true for any assigned score at an exceptional length.
    In particular the exceptional guessing prior can be chosen freely. -/
theorem any_fallback {f : ℝ → ℝ} (A : Chan) (hf : Shape f) {n b : ℕ} (hn : 0 < n)
    (hb : 0 < b) (s : ℝ) (e : 0 < f (endZ n) → s = S A hf n) :
    0 ≤ mean A (fun k => f (X n k)) - f (endZ n)*s ∧
    mean A (fun k => f (X n k)) - f (endZ n)*s ≤
      omegaF f ((b:ℝ)/n) + f (endZ n)*(((n^2:ℕ):ℝ)-1)/(2:ℝ)^b := by
  have k : f (endZ n)*s = f (endZ n)*S A hf n := by
    rcases (hf.unit (z_unit n (n^2))).1.eq_or_lt with he|he
    · rw [show f (endZ n) = 0 from he.symm,zero_mul,zero_mul]
    rw [e he]
  rw [k]
  exact score_transfer A hf hn hb

theorem unknown_detector (A : SeriesChan) :
    (∃ R : ℝ, reversibleAt A R) ↔
      ∃ r : ℝ, r < 1 ∧ Tendsto (fun n => S (A n) linear n) atTop (𝓝 r) ∧
        Tendsto (fun n => S (A n) square n - S (A n) linear n ^ 2) atTop (𝓝 0) := by
  constructor
  · rintro ⟨R,hR,h⟩
    exact ⟨_,(a_unit hR).2,(two_scores _ hR).mp h⟩
  rintro ⟨r,hr,h₁,h₂⟩
  have hm := (mean_iff A r linear lip1).mp h₁
  have hp : 0 ≤ r := ge_of_tendsto hm (Eventually.of_forall fun n =>
    tsum_nonneg fun k => mul_nonneg (z_unit n _).1 (mass_nonneg _ _))
  exact ⟨back r,(unknown A hp hr).mpr ⟨h₁,by
    simpa only [sub_add_cancel,zero_add] using h₂.add (h₁.pow 2)⟩⟩

end Info.Scale.Score
