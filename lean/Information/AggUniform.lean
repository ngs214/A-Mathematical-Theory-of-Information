import Information.AggGrowth
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

def small (d : ℕ → ℕ) (f : ℝ → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ hn : 0 < N, ∀ u : Trial (d N) N, u.measure hn f < δ

def uniformP (d : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε → small d (tail ε)
def slow (d : ℕ → ℕ) := Tendsto (fun N => g (d N) N) atTop (𝓝 0)

variable {d : ℕ → ℕ} {N m : ℕ}

theorem small_dom {f w : ℝ → ℝ} (h : small d w) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ v, f v ≤ c*w v) : small d f := by
  intro δ hδ
  filter_upwards [h (δ/(c+1)) (by positivity)] with n hn
  intro k u
  have h1 : u.measure k f ≤ c * u.measure k w := by
    rw [Trial.measure,Trial.measure,← Law.mean_smul]
    exact Law.mean_mono _ (fun _ => he _)
  have h2 := mul_le_mul_of_nonneg_left (hn k u).le hc
  have h3 : c * (δ/(c+1)) < δ := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  exact h1.trans_lt (h2.trans_lt h3)

theorem small_Lr (h : small d both) {r : ℝ} (hr : 1 ≤ r) : small d (fun v => |v|^r) := by
  obtain ⟨c,hc,k⟩ := power_excess hr
  exact small_dom h hc (fun v => k _ (abs_nonneg _))

theorem Lr_uniform {r : ℝ} (hr : 1 ≤ r) (h : small d (fun v => |v|^r)) : uniformP d := by
  intro ε hε
  have hp := rpow_pos_of_pos hε r
  apply small_dom h (inv_nonneg.mpr hp.le)
  intro v
  unfold tail
  split
  · next hv =>
    rw [← div_eq_inv_mul,one_le_div hp]
    exact rpow_le_rpow hε.le hv.le (zero_le_one.trans hr)
  exact mul_nonneg (inv_nonneg.mpr hp.le) (rpow_nonneg (abs_nonneg _) _)

theorem exp_small (hd : ∀ n, 0 < n → 0 < d n) (hs : slow d) : small d both := by
  intro δ hδ
  filter_upwards [eventually_gt_atTop 1,hs.eventually (gt_mem_nhds (half_pos hδ))]
    with n hn hk
  intro k u
  have hp := logN_pos hn
  have hq := (log_h k)
  have h1 : 0 ≤ log (d n) := log_nonneg (by exact_mod_cast hd n (by omega))
  apply (u.both_bound k).trans_lt
  apply (h_ratio k (hd n k)).trans_lt
  rw [mul_div_assoc]
  have he := div_le_div_of_nonneg_left h1 hp hq
  change g (d n) n < δ/2 at hk
  unfold g at hk
  linarith

theorem log_inverse : Tendsto (fun n : ℕ => 3 / log n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem slow_of_uniform (hd : ∀ n, 0 < n → 0 < d n) (hp : uniformP d) : slow d := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v := min ε 1
  have hv : 0 < v := lt_min hε one_pos
  filter_upwards [eventually_gt_atTop 1,hp 1 one_pos (v/8) (by positivity),
    log_inverse.eventually (gt_mem_nhds (half_pos hv))] with n hn hk hl
  have e := g_lower (hd n (by omega)) hn (hk (by omega)) (show 0 < v/8 by positivity)
  have hq : min (g (d n) n) 1 < min ε 1 := by
    change 3 / log (n:ℝ) < v/2 at hl
    change _ < v
    linarith
  have hg : 0 ≤ g (d n) n :=
    div_nonneg (log_nonneg (by exact_mod_cast hd n (by omega))) (logN_pos hn).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hg]
  exact (min_lt_iff.mp hq).elim (fun l => l.trans_le (min_le_left _ _))
    (fun l => (l.not_le (min_le_right _ _)).elim)

theorem growing (hd : ∀ n, 0 < n → 0 < d n) :
    (uniformP d ↔ slow d) ∧ (small d both ↔ slow d) ∧
    ∀ r : ℝ, 1 ≤ r → (small d (fun v => |v|^r) ↔ slow d) := by
  have h : small d both → uniformP d :=
    fun h => Lr_uniform le_rfl (small_Lr h le_rfl)
  exact ⟨⟨slow_of_uniform hd,fun e => h (exp_small hd e)⟩,
    ⟨fun e => slow_of_uniform hd (h e),exp_small hd⟩,fun _ hr =>
    ⟨fun e => slow_of_uniform hd (Lr_uniform hr e),fun e => small_Lr (exp_small hd e) hr⟩⟩

end Info.Rank.Sharp
