import Information.ScaleDeviation

/-! The two support-size hypotheses imply summable same-prior errors. -/
noncomputable section
open Finset Real Filter Topology Asymptotics
open scoped Classical
namespace Info.Scale

theorem summable_inverse_squares : Summable (fun n : ℕ => 1/(n:ℝ)^2) := by
  let g (n : ℕ) := 1 / ((n:ℝ)+1)
  have hg : HasSum (fun n : ℕ => g n - g (n+1)) (g 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
      (show g (n+1) ≤ g n by
        apply one_div_le_one_div_of_le (by positivity)
        simp)) _).mpr
    simp only [sum_range_sub']
    simpa [g] using (tendsto_const_nhds (x:=g 0)).sub gap_decay
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually _ (hg.summable.mul_left 2) ?_
  apply Eventually.of_forall
  intro i
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/((↑(i+1 : ℕ):ℝ)^2)),g,
    Nat.cast_add,Nat.cast_one]
  have hi : 0 ≤ (i:ℝ) := by positivity
  rw [abs_of_nonneg (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

variable {A : SeriesChan} {P : Priors A}

def exponentialSupport (P : Priors A) : Prop :=
  (fun n : ℕ => bits (supportSize (P n))) =O[atTop] (fun n => (n:ℝ))
def mildSupport (P : Priors A) : Prop :=
  (fun n : ℕ => bits (Rank.h (supportSize (P n)))) =o[atTop] (fun n => (n:ℝ))

theorem linear_harmonic (hp : exponentialSupport P) :
    ∃ C > 0, ∀ᶠ n in atTop, Rank.h (supportSize (P n)) ≤ C*n := by
  obtain ⟨c,hc,hb⟩ := Asymptotics.IsBigO.exists_pos hp
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨1+c*log 2,by positivity,?_⟩
  filter_upwards [hb.bound,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hu := Rank.h_diff Nat.zero_lt_one (supportSize_pos (P n))
  rw [Nat.mul_one,Rank.h_one] at hu
  have hd := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using hn :
      |bits (supportSize (P n))| ≤ c*n)
  have hv := (div_le_iff₀ hl).mp hd
  have hv' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  linarith

theorem cubic_summable (hp : exponentialSupport P) :
    Summable (fun n : ℕ => 2*Rank.h (supportSize (P n))/(n:ℝ)^3) := by
  obtain ⟨C,hC,h⟩ := linear_harmonic hp
  apply Summable.of_norm_bounded_eventually _ (summable_inverse_squares.mul_left (2*C))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hh := Rank.h_pos (supportSize_pos (P n))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2*(C*(n:ℝ))/(n:ℝ)^3 := by gcongr
    _ = _ := by field_simp; ring

theorem cubic_errors (τ : Tie) (hp : exponentialSupport P) :
    Summable (fun n => disagreement (rankRatio τ) likelihood (A n) (P n) (3*bits n)) := by
  apply Summable.of_norm_bounded_eventually _ (cubic_summable hp)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ disagreement _ _ _ _ _ from
    (chance_unit _ _ _).1)]
  exact cubic_bound _ _ _ hn

theorem harmonic_errors (τ : Tie) (hp : mildSupport P) {ε : ℝ} (he : 0 < ε) :
    Summable (fun n => disagreement (rankRatio τ) likelihood (A n) (P n) ((n:ℝ)*ε)) := by
  have ht := Asymptotics.IsLittleO.tendsto_div_nhds_zero hp
  have hg := summable_geometric_of_lt_one (rpow_nonneg zero_le_two _)
    (rpow_lt_one_of_one_lt_of_neg (show (1:ℝ)<2 by norm_num) (by linarith : -ε/2 < 0))
  apply Summable.of_norm_bounded_eventually _ (hg.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos he)),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn
  have hb := (logb_le_iff_le_rpow one_lt_two (Rank.h_pos (supportSize_pos (P n)))).mp hh
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ disagreement _ _ _ _ _ from
    (chance_unit _ _ _).1)]
  apply le_trans (deviation_bound _ _ _ _)
  calc
    _ ≤ 2*(2:ℝ)^(ε/2*n)/(2:ℝ)^((n:ℝ)*ε) := by gcongr
    _ = _ := by rw [mul_div_assoc,← rpow_sub zero_lt_two,← rpow_mul_natCast zero_le_two]
                congr 2; ring

def summableGaps (T U : Stat) (P : Priors A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Summable (fun n => disagreement T U (A n) (P n) ((n:ℝ)*ε))

theorem support_errors (τ : Tie) (hp : exponentialSupport P ∨ mildSupport P) :
    summableGaps (rankRatio τ) likelihood P := by
  intro ε he
  rcases hp with hp|hp
  · have h : Tendsto (fun n : ℕ => 3*bits n/n) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hh := (ht.const_mul 3).div_const (log 2)
      rw [mul_zero,zero_div] at hh
      exact hh.congr fun n => by dsimp [bits,logb]; ring
    apply Summable.of_norm_bounded_eventually _ (cubic_errors τ hp)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h.eventually (ge_mem_nhds he),eventually_gt_atTop (0:ℕ)] with n hn hn'
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ disagreement _ _ _ _ _ from
      (chance_unit _ _ _).1)]
    have hb := (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn
    rw [mul_comm ε] at hb
    exact chance_mono _ _ fun _ _ _ _ h' => hb.trans_lt h'
  · exact harmonic_errors τ hp he

end Info.Scale
