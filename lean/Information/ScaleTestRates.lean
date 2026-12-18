import Information.ScaleSpectrumTest

/-! General channel information-spectrum thresholds. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale
variable {A : SeriesChan} {r s : ℝ} {T : Stat}

def Btest (T : Stat) (A : SeriesChan) (r : ℝ) (n : ℕ) :=
  bestTest T (A n) ((2:ℝ)^((n:ℝ)*r))

theorem Btest_unit (T : Stat) (A : SeriesChan) (r : ℝ) (n : ℕ) :
    Btest T A r n ∈ Set.Icc (0:ℝ) 1 := best_unit _ _ _

theorem Btest_upper (h : TestInequalities T) (A : SeriesChan) (hr : 0 < r)
    (s : ℝ) (n : ℕ) (hn : 0 < n) :
    Btest T A r n ≤ pm (A n) (labels s n) + (labels s n).val * frac n r := by
  let t := (2:ℝ)^((n:ℝ)*r)
  let m := labels s n
  have ht : 1 < t := Real.one_lt_rpow one_lt_two (by positivity)
  have he := (h (A n) ht m).1
  have hf := one_add_mul_le_pow (show -2 ≤ -(1/t) by
    linarith [(div_le_one (zero_lt_one.trans ht)).mpr ht.le]) (m.val-1)
  rw [Nat.cast_sub m.pos,Nat.cast_one,← sub_eq_add_neg] at hf
  have hu := (mul_le_mul_of_nonneg_left hf (best_unit T (A n) t).1).trans he
  have hp := mul_le_of_le_one_left (show 0 ≤ (m.val:ℝ) * (1/t)
    from mul_nonneg (Nat.cast_nonneg _) (by positivity)) (best_unit T (A n) t).2
  have hh := mul_nonneg (best_unit T (A n) t).1 (show 0 ≤ 1/t by positivity)
  change bestTest T (A n) t ≤ pm (A n) m + m.val * t⁻¹
  rw [← one_div]
  linarith

theorem Btest_lower (h : TestInequalities T) (A : SeriesChan) (hr : 0 < r)
    (s : ℝ) (n : ℕ) (hn : 0 < n) :
    pm (A n) (words s n) ≤ Btest T A r n + ((words r n).val:ℝ)/(words s n).val := by
  have ht : 1 < (2:ℝ)^((n:ℝ)*r) := Real.one_lt_rpow one_lt_two (by positivity)
  apply (h (A n) ht (words s n)).2.trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change _ ≤ ((2^⌈(n:ℝ)*r⌉₊ : ℕ) : ℝ)
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)

theorem Btest_tx (h : TestInequalities T) (hr : 0 < r) (hc : (r:EReal) < Ctx A) :
    Tendsto (Btest T A r) atTop (𝓝 1) := by
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real hc
  have hrs := EReal.coe_lt_coe_iff.mp hs
  have hs0 := (hr.trans hrs).le
  have h₁ := (show Tendsto _ _ _ from tx_words hs0 hs').add
    (ratio_zero (words_rate hr.le) (words_rate hs0) hrs)
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).sub h₁
  rw [zero_add,sub_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds _
    (Eventually.of_forall fun n => (Btest_unit _ _ _ _).2)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [err,pm_loss]
  linarith [Btest_lower h A hr s n hn]

theorem Btest_sim (h : TestInequalities T) (hr : 0 < r) (hc : Csim A < (r:EReal)) :
    Tendsto (Btest T A r) atTop (𝓝 0) := by
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real hc
  obtain ⟨u,hu,hu'⟩ := EReal.exists_between_coe_real hs
  have hu0 := EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans hu.le)
  have hus := EReal.coe_lt_coe_iff.mp hu'
  have hs0 := hu0.trans hus.le
  have ht := ((show Tendsto _ _ _ from sim_labels hu).add
    (ratio_zero (rate_labels hu0) (rate_labels hs0) hus)).add
    (frac_decay hs0 (EReal.coe_lt_coe_iff.mp hs'))
  simp only [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => (Btest_unit _ _ _ _).1)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (Btest_upper h A hr s n hn).trans
    (add_le_add (sub_le_iff_le_add.mp (code_lower _ _ _)) le_rfl)

theorem Btest_to_tx (h : TestInequalities T) (hr : 0 < r)
    (hc : Tendsto (Btest T A r) atTop (𝓝 1)) : (r:EReal) ≤ Ctx A := by
  apply tx_cut.mp
  intro t ht
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht hr)
  obtain ⟨hts,hs0⟩ := max_lt_iff.mp hs
  refine ⟨labels s,?_,(rate_labels hs0.le).eventually (le_mem_nhds hts)⟩
  have hu := ((tendsto_const_nhds (x:=(1:ℝ))).sub hc).add (frac_decay hs0.le hs')
  rw [sub_self,zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => err_nn _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [err,pm_loss]
  linarith [Btest_upper h A hr s n hn]

theorem Btest_to_sim (h : TestInequalities T) (hr : 0 < r)
    (hc : Tendsto (Btest T A r) atTop (𝓝 0)) : Csim A ≤ (r:EReal) := by
  apply sim_cut.mp
  intro t ht
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have hs0 := (hr.trans hs).le
  refine ⟨words s,?_,(words_rate hs0).eventually (ge_mem_nhds hs')⟩
  have hu := hc.add (ratio_zero (words_rate hr.le) (words_rate hs0) hs)
  rw [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => err_nn _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply (code_upper_even _ _).trans
  apply le_trans _ (Btest_lower h A hr s n hn)
  apply pm_antitone
  change (words s n).val ≤ 2 * (words s n).val
  omega

end Info.Scale
