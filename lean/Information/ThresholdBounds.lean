import Information.OffsetZero
noncomputable section
open Filter Topology Finset Real
namespace Info.Scale
variable {K R r t η : ℝ} {A : SeriesChan}

theorem positive_subsequence (hk : 0 < K) (ht : 0 < t) (he : 0 < η)
    (h : ∃ᶠ n in atTop, η ≤ rankTail A K r n) :
    r + bits η / t ≤ limsup (curve A K t) atTop := by
  apply le_limsup_of_frequently_le _ (bounded_curve A t hk).2
  refine h.mono fun n hn => ?_
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) he
    (hn.trans (scale_bound (positive_cut (A n) K r n ht).1))
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hh
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ ht,bits,curve]
  linarith

theorem negative_subsequence (hk : 0 < K) (ht : 0 < t) (he : 0 < η)
    (h : ∃ᶠ n in atTop, η ≤ 1-rankTail A K r n) :
    liminf (curve A K (-t)) atTop ≤ r - bits η / t := by
  apply liminf_le_of_frequently_le _ (bounded_curve A (-t) hk).1
  refine h.mono fun n hn => ?_
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) he
    (hn.trans (scale_bound (negative_cut (A n) K r n ht).1))
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hh
  rw [le_sub_comm,div_le_iff₀ ht,bits,curve]
  linarith

theorem threshold_limsup (ht : 0 < t) (h : Tendsto (curve A K t) atTop (𝓝 R)) (r : ℝ) :
    limsup (rankTail A K r) atTop ≤ (2:ℝ)^(-t*(r-R)) := by
  have hh := exp2_lim ((h.const_mul t).sub_const (t*r))
  rw [show t*R-t*r = -t*(r-R) by ring] at hh
  apply le_trans _ hh.limsup_eq.le
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    scale_bound (positive_cut (A n) K r n ht).1)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
        (rankTail_unit A K r n).1)).isCoboundedUnder_le hh.isBoundedUnder_le

theorem mean_positive (hr : 0 ≤ R) (hk : R < K) (ht : 0 < t) (e : Codes A K)
    (hs : Csim A = (R:EReal)) :
    Tendsto (fun n => avg (codeLaw (A n) (e n))
      (fun i => max ((2:ℝ)^(t*Z (A n) n (e n) i.1 i.2) - 2^(t*R)) 0)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun x hx => Eventually.of_forall fun n => hx.trans_le
      (sum_nonneg fun i _ => mul_nonneg (Law.nonneg _ _) (le_max_right _ _))
  intro x hx
  have hc : Tendsto (fun s : ℝ => (2:ℝ)^(t*s)-(2:ℝ)^(t*R)) (𝓝[>] R) (𝓝 0) := by
    have hl : Tendsto (fun s : ℝ => s) (𝓝[>] R) (𝓝 R) := nhdsWithin_le_nhds
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    simpa only [sub_self] using (((hl.const_mul t).const_mul (log 2)).rexp).sub_const
      (exp (log 2*(t*R)))
  obtain ⟨s,hs',hx'⟩ := (eventually_mem_nhdsWithin.and (hc.eventually (gt_mem_nhds hx))).exists
  change R < s at hs'
  let c : ℝ := 2^(t*s)-2^(t*R)
  have hc' : 0 < c := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (mul_lt_mul_of_pos_left hs' ht))
  have hu := ((exp2_lim ((Kround_limit (hr.trans hk.le)).const_mul t)).mul
    (test_upper hr hk hs hs')).const_add c
  rw [mul_zero,add_zero] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hx')] with n hn
  apply lt_of_le_of_lt _ hn
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((threshold_max (A n) K s n).2 (e n)) (by positivity)))
  rw [rate_avg,← avg_linear]
  apply avg_mono
  rintro ⟨i,y⟩ _
  dsimp only
  split
  · rw [mul_one]
    apply max_le _ (by positivity)
    have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (mul_le_mul_of_nonneg_left (Z_bound (A n) K n (e n) i y).2 ht.le)
    exact (sub_le_self _ (by positivity)).trans (hz.trans (le_add_of_nonneg_left hc'.le))
  next h =>
    rw [mul_zero,add_zero]
    exact max_le (sub_le_sub (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.le)) le_rfl) hc'.le
theorem exp_mean_distance (hr : 0 ≤ R) (hk : R < K) (ht : 0 < t) (e : Codes A K)
    (hs : Csim A = (R:EReal)) (h : Tendsto (fun n => objective (A n) n (e n) t) atTop (𝓝 R)) :
    Tendsto (fun n => avg (codeLaw (A n) (e n))
      (fun i => |(2:ℝ)^(t*Z (A n) n (e n) i.1 i.2) - 2^(t*R)|)) atTop (𝓝 0) := by
  have hm := ((mean_positive hr hk ht e hs).const_mul 2).sub ((exp2_lim (h.const_mul t)).sub_const
    ((2:ℝ)^(t*R)))
  rw [mul_zero,sub_self,sub_zero] at hm
  apply hm.congr
  intro n
  dsimp only
  rw [moment_eq _ _ _ ht.ne']
  let q := codeLaw (A n) (e n)
  let v : ℝ := (2:ℝ)^(t*R)
  have he : v = ∑ i, q.p i * v := by rw [← sum_mul,q.total,one_mul]
  unfold moment avg
  conv_lhs => rhs; rhs; change v; rw [he]
  simp only [mul_sum,← sum_sub_distrib,q,v]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [abs_eq_max_neg]
  rcases le_total ((2:ℝ)^(t*R)) ((2:ℝ)^(t*Z (A n) n (e n) i.1 i.2)) with h₁|h₁
  · rw [max_eq_left (sub_nonneg.mpr h₁),max_eq_left (by linarith)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h₁),max_eq_right (by linarith)]
  ring
end Info.Scale
