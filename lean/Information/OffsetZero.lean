import Information.Criterion
noncomputable section
open Filter Topology
namespace Info.Scale
variable {K r t : ℝ}

theorem zero_cut (A : Chan) (K : ℝ) (n : ℕ) (ht : 0 < t) (hr : 0 < r) :
    threshold A K r n ≤ ((2:ℝ)^(t*Gamma A K t n)-1)/(2^(t*r)-1) := by
  obtain ⟨e,he⟩ := (threshold_max A K r n).1
  rw [le_div_iff₀' (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos ht hr))),
    le_sub_iff_add_le',he,rate_avg,← avg_linear]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left ((Gamma_max A K t n).2 e) ht.le))
  rw [moment_eq _ _ _ ht.ne']
  apply avg_mono
  rintro ⟨i,y⟩ _
  dsimp only
  split
  next h =>
    rw [mul_one,add_sub_cancel]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h ht.le)
  rw [mul_zero,add_zero]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg ht.le (Z_bound A K n e i y).1)

theorem one_offset_zero (A : SeriesChan) (hk : 0 < K) (ht : 0 < t) :
    FirstEquiv A (ref 0) ↔ Tendsto (curve A K t) atTop (𝓝 0) := by
  refine ⟨curve_of_first le_rfl hk ht,?_⟩
  intro h
  have hc : Csim A ≤ ((0:ℝ):EReal) := by
    by_contra! hs
    obtain ⟨r,h₁,h₂⟩ := EReal.exists_between_coe_real
      (lt_min hs (EReal.coe_lt_coe_iff.mpr hk))
    have hr := EReal.coe_lt_coe_iff.mp h₁
    have hu := ((exp2_lim (h.const_mul t)).sub_const 1).div_const ((2:ℝ)^(t*r)-1)
    rw [mul_zero,Real.rpow_zero,sub_self,zero_div] at hu
    apply not_le_of_gt (lt_of_lt_of_le h₂ (min_le_left _ _))
    exact sim_of_th hr (EReal.coe_le_coe_iff.mp (h₂.le.trans (min_le_right _ _)))
      (squeeze_zero (fun n => (rankTail_unit A K r n).1) (fun n => zero_cut _ _ _ ht hr) hu)
  exact (reversible_rates A le_rfl).mpr
    ⟨le_antisymm ((rates_order A).trans hc) (EReal.coe_zero.le.trans (ctx_nonnegative _)),
     le_antisymm hc (EReal.coe_zero.le.trans (csim_nonnegative _))⟩

theorem negative_min (A : Chan) (K : ℝ) (n : ℕ) (ht : t < 0)
    (e : Fin (words K n) → A.X) :
    (2:ℝ)^(t*Gamma A K t n) ≤ moment A n e t := by
  rw [← moment_eq A n e ht.ne]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left ((Gamma_max A K t n).2 e) ht.le)
end Info.Scale
