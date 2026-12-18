import Information.ScoreTransform
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale.Score
variable {A : SeriesChan} {r : ℝ} {n : ℕ}

theorem has_prob (B : Chan) (E : Set ℕ) :
    HasSum (fun i => if i ∈ E then mass B i else 0) (prob B E) :=
  (Summable.of_nonneg_of_le (fun i => by split <;> simp [mass_nonneg])
    (fun i => by split <;> simp [mass_nonneg]) (law_total B).summable).hasSum

theorem moment_lim (hr : r ∈ Set.Icc (0:ℝ) 1) (hc : concentrated A r)
    {f : ℝ → ℝ} (hf : Shape f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x - f y| ≤ 2*|x-y|) :
    Tendsto (fun n => mean (A n) (fun i => f (X n i))) atTop (𝓝 (f r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(hc (ε/4) (by linarith)).eventually (gt_mem_nhds (show 0 < ε/2 by linarith))]
    with n hn
  let E := {i | ε/4 ≤ |X n i-r|}
  let g := fun i => f (X n i)
  have hg (i) : g i ∈ Set.Icc (0:ℝ) 1 := hf.unit (z_unit _ _)
  have he := ((law_total (A n)).mul_left (ε/2)).add (has_prob (A n) E)
  have hs := (has_mean (A n) hg).sub ((law_total (A n)).mul_left (f r))
  have hb (i) : |g i * mass (A n) i - f r * mass (A n) i| ≤
      ε/2 * mass (A n) i + (if i ∈ E then mass (A n) i else 0) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (mass_nonneg _ _)]
    split
    next =>
      have hu : |g i - f r| ≤ 1 := abs_le.mpr ⟨by linarith [(hg i).1,(hf.unit hr).2],
        by linarith [(hg i).2,(hf.unit hr).1]⟩
      exact (mul_le_of_le_one_left (mass_nonneg _ _) hu).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (mass_nonneg _ _)))
    next hx =>
      rw [add_zero]
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
      exact (h _ (z_unit _ _) _ hr).trans (by
        change ¬ ε/4 ≤ |X n i - r| at hx
        unfold X at hx
        linarith)
  have hu := compare hs he (fun i => (abs_le.mp (hb i)).2)
  have hl := compare he.neg hs (fun i => (abs_le.mp (hb i)).1)
  rw [Real.dist_eq,abs_lt]
  change prob (A n) E < ε/2 at hn
  change -ε < mean (A n) g - f r ∧ mean (A n) g - f r < ε
  constructor <;> linarith

def mse (B : Chan) (n : ℕ) (r : ℝ) := mean B (fun i => (X n i - r)^2)
theorem mse_sum (B : Chan) (n : ℕ) (r : ℝ) :
    HasSum (fun i => (X n i - r)^2 * mass B i) (m2 B n-2*r*m1 B n+r^2) := by
  have h₁ := has_mean B (g:=X n) (fun _ => z_unit _ _)
  have h₂ := has_mean B (g:=fun i => (X n i)^2) (fun i => square.unit (z_unit _ _))
  have hh := (h₂.sub (h₁.mul_left (2*r))).add ((law_total B).mul_left (r^2))
  rw [mul_one] at hh
  exact hh.congr_fun fun i => by ring
theorem mse_eq (B : Chan) (n : ℕ) (r : ℝ) : mse B n r = m2 B n-2*r*m1 B n+r^2 :=
  (mse_sum B n r).tsum_eq

theorem tail_mse (B : Chan) (n : ℕ) (E : Set ℕ) (r d : ℝ)
    (hd : 0 ≤ d) (h : ∀ i ∈ E, d ≤ |X n i-r|) :
    d^2 * prob B E ≤ mse B n r := by
  rw [mse_eq]
  apply compare ((has_prob B E).mul_left (d^2)) (mse_sum _ _ _)
  intro i
  split
  next hi =>
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
    simpa using pow_le_pow_left₀ hd (h i hi) 2
  rw [mul_zero]
  exact mul_nonneg (sq_nonneg _) (mass_nonneg _ _)

theorem two_moments (A : SeriesChan) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    concentrated A r ↔ Tendsto (fun n => m1 (A n) n) atTop (𝓝 r) ∧
    Tendsto (fun n => m2 (A n) n) atTop (𝓝 (r^2)) := by
  constructor
  · exact fun h => ⟨moment_lim hr h linear lip1,moment_lim hr h square lip2⟩
  rintro ⟨h₁,h₂⟩ ε hε
  have hl := ((h₂.sub (h₁.const_mul (2*r))).add_const (r^2)).div_const (ε^2)
  rw [show (r^2 - 2*r*r + r^2)/ε^2 = 0 by ring] at hl
  apply squeeze_zero (fun n => prob_pos _ _) _ hl
  intro n
  rw [le_div_iff₀' (by positivity),← mse_eq]
  exact tail_mse _ _ _ _ _ hε.le (fun _ hi => hi)

theorem two_scores (A : SeriesChan) {R : ℝ} (hr : 0 ≤ R) :
    FirstEquiv A (ref R) ↔
      Tendsto (fun n => S (A n) linear n) atTop (𝓝 (a R)) ∧
      Tendsto (fun n => S (A n) square n - S (A n) linear n ^ 2) atTop (𝓝 0) := by
  rw [(first_concentrate A hr).2,transform A hr,two_moments A ⟨(a_unit hr).1,(a_unit hr).2.le⟩]
  have h₁ := mean_iff A (a R) linear lip1
  have h₂ := mean_iff A (a R ^ 2) square lip2
  constructor
  · rintro ⟨hx,hy⟩
    have hs := h₁.mpr hx
    exact ⟨hs,by simpa only [sub_self] using (h₂.mpr hy).sub (hs.pow 2)⟩
  rintro ⟨hx,hy⟩
  exact ⟨h₁.mp hx,h₂.mp (by simpa only [zero_add,sub_add_cancel] using hy.add (hx.pow 2))⟩
end Info.Scale.Score
