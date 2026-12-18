import Information.ScaleThreshold
import Information.Rates

noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale
variable {A : SeriesChan} {K r s : ℝ}

theorem words_rate (h : 0 ≤ r) : Tendsto (rate (words r)) atTop (𝓝 r) := by
  have ht : Tendsto (fun n : ℕ => r + 1 / (n:ℝ)) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x:=r)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rate,words,powTwo_bits,le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm r]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rate,words,powTwo_bits,div_le_iff₀ (Nat.cast_pos.mpr hn),add_mul,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',mul_comm r]
    exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) h)).le

theorem frac_decay (hs : 0 ≤ s) (h : s < r) :
    Tendsto (fun n => ((labels s n).val:ℝ) * frac n r) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (frac_pos _ _).le) ?_
    (ratio_zero (rate_labels hs) (rate_labels (hs.trans h.le)) h)
  intro n
  rw [frac,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (labels r n).pos)
  change ((2^⌊(n:ℝ)*r⌋₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hs.trans h.le)))

theorem tx_words (hr : 0 ≤ r) (h : (r:EReal) < Ctx A) : tx A (words r) := by
  obtain ⟨u,hu,hu'⟩ := EReal.exists_between_coe_real h
  obtain ⟨v,hv,hv'⟩ := exists_between (EReal.coe_lt_coe_iff.mp hu)
  obtain ⟨m,hm,he⟩ := (tx_cut.mpr hu'.le) v hv'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ _ _ from hm) (Eventually.of_forall fun n => err_nn _ _)
  filter_upwards [he,eventually_gt_atTop 0,(words_rate hr).eventually (gt_mem_nhds hv)]
    with n hn hn' hb
  exact err_mono ((J_ord _ _).mpr ((rate_le hn').mp (hb.le.trans hn))) _

theorem sim_labels (h : Csim A < (r:EReal)) : simulate A (labels r) := by
  have hr := (EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans h.le))
  obtain ⟨u,hu,hu'⟩ := EReal.exists_between_coe_real h
  obtain ⟨v,hv,hv'⟩ := exists_between (EReal.coe_lt_coe_iff.mp hu')
  obtain ⟨m,hm,he⟩ := (sim_cut.mpr hu.le) v hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ _ _ from hm) (Eventually.of_forall fun n => err_nn _ _)
  filter_upwards [he,eventually_gt_atTop 0,(rate_labels hr).eventually (lt_mem_nhds hv')]
    with n hn hn' hb
  exact err_anti ((J_ord _ _).mpr ((rate_le hn').mp (hn.trans hb.le))) _

theorem th_tx (hr : 0 < r) (hk : r ≤ K) (h : (r:EReal) < Ctx A) :
    Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (show Tendsto _ _ _ from tx_words hr.le h)
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [err,pm_loss,sub_sub_cancel]
    exact rank_lower _ hn hk
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [threshold_eq _ hn]
    exact (list_unit _ _ _).2

theorem tx_of_th (hr : 0 < r) (hk : r ≤ K)
    (h : Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 1)) : (r:EReal) ≤ Ctx A := by
  apply tx_cut.mp
  intro t ht
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ht hr)
  obtain ⟨hts,hs0⟩ := max_lt_iff.mp hs
  refine ⟨labels s,?_,(rate_labels hs0.le).eventually (le_mem_nhds hts)⟩
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub h).add (frac_decay hs0.le hs')
  rw [sub_self,zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => err_nn _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [err,pm_loss]
  linarith [(rank_four (A n) hn hr hk (labels s n) 1).2.1,frac_pos n r]

theorem th_sim (hr : 0 < r) (hk : r ≤ K) (h : Csim A < (r:EReal)) :
    Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 0) := by
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real h
  have hs0 := EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans hs.le)
  have hh := (show Tendsto _ _ _ from sim_labels hs).add
    (frac_decay hs0 (EReal.coe_lt_coe_iff.mp hs'))
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [threshold_eq _ hn]
    exact (list_unit _ _ _).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (rank_four _ hn hr hk 1 (labels s n)).2.2.2

theorem sim_of_th (hr : 0 < r) (hk : r ≤ K)
    (h : Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 0)) : Csim A ≤ (r:EReal) := by
  have hh : simulate A (words r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => err_nn _ _)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (code_upper_even _ _).trans
    apply le_trans _ (rank_lower _ hn hk)
    apply pm_antitone
    change (words r n).val ≤ 2 * (words r n).val
    omega
  exact sim_cut.mp fun t ht => ⟨_,hh,(words_rate hr.le).eventually (ge_mem_nhds ht)⟩

theorem rank_two (A : SeriesChan) (hr : 0 < r) (hk : r ≤ K) :
    ((r:EReal) < Ctx A → Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 1)) ∧
    (Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 1) → (r:EReal) ≤ Ctx A) ∧
    (Csim A < (r:EReal) → Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 0)) ∧
    (Tendsto (fun n => threshold (A n) K r n) atTop (𝓝 0) → Csim A ≤ (r:EReal)) :=
  ⟨th_tx hr hk,tx_of_th hr hk,th_sim hr hk,sim_of_th hr hk⟩

end Info.Scale
