import Information.ScaleSpectrum

noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale
variable {T : Stat}

theorem low_formula (A : SeriesChan) (h : TestInequalities T) (hp : Positive T) (hz : Neutral T) :
    Ctx A = lowSup T A := by
  apply le_antisymm
  · by_contra! hc
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hc
    have hr0 := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (spectra_nn hz A).1).trans_lt hr)
    obtain ⟨P,hP⟩ := approx_prior T A r
    have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub (Btest_tx h hr0 hr')).add gap_decay
    rw [sub_self,zero_add] at ht
    have hb : Tendsto (below T P r) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun n => (chance_unit _ _ _).1)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change below T P r n ≤ _
      rw [below_eq hp P r hn]
      linarith [hP n]
    exact not_le_of_gt hr (le_trans (le_iSup
      (fun t : {t : ℝ // Tendsto (below T P t) atTop (𝓝 0)} => (t.val:EReal)) ⟨r,hb⟩)
      (le_iSup (lowSpec T (A:=A)) P))
  · apply iSup_le
    intro P
    apply iSup_le
    rintro ⟨r,hr⟩
    rcases le_or_gt r 0 with hn|hn
    · exact (EReal.coe_le_coe_iff.mpr hn).trans (EReal.coe_zero.le.trans (ctx_nonnegative A))
    apply Btest_to_tx h hn
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hr
    rw [sub_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds _
      (Eventually.of_forall fun n => (Btest_unit _ _ _ _).2)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
    rw [below_eq hp P r hn',sub_sub_cancel]
    exact test_le_best _ _ _ _

theorem high_formula (A : SeriesChan) (h : TestInequalities T) (hp : Positive T) (hz : Neutral T) :
    Csim A = highSup T A := by
  apply le_antisymm
  · by_contra! hc
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hc
    have hr0 := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (spectra_nn hz A).2).trans_lt hr)
    obtain ⟨P,hP⟩ := approx_prior T A r
    have hh : highSpec T P < (r:EReal) := (le_iSup (highSpec T (A:=A)) P).trans_lt hr
    obtain ⟨⟨s,hs⟩,hs'⟩ := iInf_lt_iff.mp hh
    have ht := hs.add gap_decay
    rw [zero_add] at ht
    apply not_le_of_gt hr'
    apply Btest_to_sim h hr0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun n => (Btest_unit _ _ _ _).1)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (hP n).trans (add_le_add (above_lo hp P (EReal.coe_lt_coe_iff.mp hs') hn) le_rfl)
  · apply iSup_le
    intro P
    by_contra! hc
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hc
    have hr0 := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans_lt hr)
    have ht : Tendsto (above T P r) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Btest_sim h hr0 hr)
        (Eventually.of_forall fun n => (chance_unit _ _ _).1)
      exact (eventually_gt_atTop (0:ℕ)).mono fun _ hn => above_hi hp P r hn
    exact not_le_of_gt hr' (iInf_le
      (fun t : {t : ℝ // Tendsto (above T P t) atTop (𝓝 0)} => (t.val:EReal)) ⟨r,ht⟩)

theorem information_spectra (A : SeriesChan) (τ : Tie) :
    Ctx A = lowSup likelihood A ∧ Csim A = highSup likelihood A ∧
    Ctx A = lowSup (rankRatio τ) A ∧ Csim A = highSup (rankRatio τ) A :=
  ⟨low_formula A (two_tests τ).1 likelihood_pos likelihood_neutral,
    high_formula A (two_tests τ).1 likelihood_pos likelihood_neutral,
    low_formula A (two_tests τ).2.1 (ratio_pos τ) (ratio_neutral τ),
    high_formula A (two_tests τ).2.1 (ratio_pos τ) (ratio_neutral τ)⟩

end Info.Scale
