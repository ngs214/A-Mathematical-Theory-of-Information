import Information.ScoreMoment
noncomputable section
open Filter Topology Real
namespace Info.Scale.Score
theorem shift_limit : Tendsto (fun n : ℕ => (shift n:ℝ)/n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => logb 2 (n+1:ℝ)/(n+1:ℝ)) atTop (𝓝 0) := by
    have hi := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).div_const (log 2)
    simpa only [Function.comp_def,id_eq,logb,zero_div,div_right_comm _ (log 2)] using hi
  have he : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ((hl.const_mul 3).mul (he.const_add 1)).add he
  simp only [mul_zero,zero_mul,zero_add] at hu
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  have hp : 0 ≤ logb 2 (n+1:ℝ) := logb_nonneg (by norm_num) (by simp)
  apply le_trans (div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤3) hp)).le (Nat.cast_nonneg n))
  exact le_of_eq (by field_simp)

theorem eps_limit : Tendsto (fun n => epsilon n (shift n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)^2/(2:ℝ)^shift n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans _ (shift_exp n)
    nlinarith [sq_nonneg (n:ℝ)]
  simpa only [epsilon,mul_zero,zero_add] using (shift_limit.const_mul 2).add he

theorem mean_iff (A : SeriesChan) (r : ℝ) {f : ℝ → ℝ} (hf : Shape f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x - f y| ≤ 2*|x-y|) :
    Tendsto (fun n => S (A n) hf n) atTop (𝓝 r) ↔
    Tendsto (fun n => mean (A n) (fun i => f (X n i))) atTop (𝓝 r) := by
  have hd : Tendsto (fun n => f (endZ n)) atTop (𝓝 1) := by
    have hm := (hf.cont 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨end_limit,Eventually.of_forall fun n => z_unit n (n^2)⟩)
    rw [hf.one] at hm
    exact hm
  have hg : Tendsto (fun n => mean (A n) (fun k => f (X n k)) - f (endZ n)*S (A n) hf n)
      atTop (𝓝 0) := by
    have he := (eventually_gt_atTop (0:ℕ)).mono fun n hn =>
      moment_bound (A n) hf h hn (shift_pos hn)
    exact squeeze_zero' (he.mono fun _ hn => hn.1) (he.mono fun _ hn => hn.2) eps_limit
  constructor
  · intro hs
    simpa only [zero_add,one_mul,sub_add_cancel] using hg.add (hd.mul hs)
  intro hm
  have hu := (hm.sub hg).div hd one_ne_zero
  simp only [sub_sub_cancel,sub_zero,div_one] at hu
  apply hu.congr'
  filter_upwards [denom_pos hf] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'
end Info.Scale.Score
