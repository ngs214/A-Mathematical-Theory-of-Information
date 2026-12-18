import Information.ScaleCoupling

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

theorem chance_split (W : Chan) (P : Law W.X) {E F G : W.X → W.Y → Prop}
    (h : ∀ x y, E x y → F x y ∨ G x y) :
    chance W P E ≤ chance W P F + chance W P G := by
  unfold chance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have h1 := mul_nonneg (P.nonneg x) ((W.W x).nonneg y)
  have h2 := h x y
  split_ifs <;> first | linarith | tauto

variable {A : SeriesChan} {P : Priors A} {T U : Stat} {r s : ℝ}

theorem summableGaps.symm (h : summableGaps T U P) : summableGaps U T P := by
  intro ε hε
  apply (h ε hε).congr
  intro n
  simp only [disagreement,abs_sub_comm (bits (T _ _ _ _))]

theorem transfer_below (hp : summableGaps T U P) (h : r < s)
    (hU : Tendsto (below U P s) atTop (𝓝 0)) :
    Tendsto (below T P r) atTop (𝓝 0) := by
  have ht := hU.add (hp (s-r) (sub_pos.mpr h)).tendsto_atTop_zero
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun n => (chance_unit _ _ _).1) _ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply chance_split
  intro x y hx
  refine or_iff_not_imp_left.mpr fun he => ?_
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu := (le_div_iff₀ h0).mp (le_of_not_gt he)
  have ht' := (div_lt_iff₀ h0).mp hx
  apply lt_abs.mpr
  right
  linarith

theorem transfer_above (hp : summableGaps T U P) (h : r < s)
    (hU : Tendsto (above U P r) atTop (𝓝 0)) :
    Tendsto (above T P s) atTop (𝓝 0) := by
  have ht := hU.add (hp (s-r) (sub_pos.mpr h)).tendsto_atTop_zero
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun n => (chance_unit _ _ _).1) _ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply chance_split
  intro x y hx
  refine or_iff_not_imp_left.mpr fun he => ?_
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu := (div_le_iff₀ h0).mp (le_of_not_gt he)
  have ht' := (lt_div_iff₀ h0).mp hx
  apply lt_abs.mpr
  left
  linarith

theorem low_transfer (hp : summableGaps T U P) : lowSpec U P ≤ lowSpec T P := by
  apply iSup_le
  rintro ⟨s,hs⟩
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h
  exact not_le_of_gt hr (le_iSup
    (fun u : {u : ℝ // Tendsto (below T P u) atTop (𝓝 0)} => (u.val:EReal))
    ⟨r,transfer_below hp (EReal.coe_lt_coe_iff.mp hr') hs⟩)

theorem high_transfer (hp : summableGaps T U P) : highSpec T P ≤ highSpec U P := by
  apply le_iInf
  rintro ⟨r,hr⟩
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real h
  exact not_le_of_gt hs' (iInf_le
    (fun u : {u : ℝ // Tendsto (above T P u) atTop (𝓝 0)} => (u.val:EReal))
    ⟨s,transfer_above hp (EReal.coe_lt_coe_iff.mp hs) hr⟩)

theorem same_prior (τ : Tie) (hp : exponentialSupport P ∨ mildSupport P) :
    lowSpec (rankRatio τ) P = lowSpec likelihood P ∧
    highSpec (rankRatio τ) P = highSpec likelihood P := by
  have h := support_errors τ hp
  exact ⟨le_antisymm (low_transfer h.symm) (low_transfer h),
    le_antisymm (high_transfer h) (high_transfer h.symm)⟩

theorem nonpositive_test (hz : Neutral T) (hr : r ≤ 0) (n : ℕ) : Btest T A r n = 1 := by
  apply le_antisymm (Btest_unit _ _ _ _).2
  let x := Classical.choice (A n).nx
  let P := Law.pure x
  apply le_trans _ (test_le_best _ _ P _)
  have hh : 1 = chance (A n) P (fun _ _ => True) := by simp [chance,← mul_sum,Law.total]
  rw [hh]
  apply chance_mono
  intro z y hz' hy _
  have he : x = z := by
    by_contra hne
    simp [P,Law.pure,hne] at hz'
  subst z
  change _ ≤ T (A n) (Law.pure x) x y
  rw [hz _ _ _ hy]
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr)

theorem test_thresholds (A : SeriesChan) (ht : TestInequalities T) (hz : Neutral T) :
    Ctx A = (⨆ r : {r : ℝ // Tendsto (Btest T A r) atTop (𝓝 1)}, (r.val:EReal)) ∧
    Csim A = (⨅ r : {r : ℝ // Tendsto (Btest T A r) atTop (𝓝 0)}, (r.val:EReal)) := by
  have hz' (r : ℝ) (hr : r ≤ 0) : Tendsto (Btest T A r) atTop (𝓝 1) := by
    rw [show Btest T A r = _ from funext (nonpositive_test hz hr)]
    exact tendsto_const_nhds
  constructor
  · apply le_antisymm
    · by_contra! h
      obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h
      apply not_le_of_gt hr
      refine le_iSup (fun u : {u : ℝ // Tendsto (Btest T A u) atTop (𝓝 1)} => (u.val:EReal)) ⟨r,?_⟩
      rcases le_or_gt r 0 with h0|h0
      · exact hz' r h0
      · exact Btest_tx ht h0 hr'
    · apply iSup_le
      rintro ⟨r,hr⟩
      rcases le_or_gt r 0 with h0|h0
      · exact (EReal.coe_le_coe_iff.mpr h0).trans (EReal.coe_zero.le.trans (ctx_nonnegative A))
      · exact Btest_to_tx ht h0 hr
  · apply le_antisymm
    · apply le_iInf
      rintro ⟨r,hr⟩
      rcases le_or_gt r 0 with h0|h0
      · exact (zero_ne_one (tendsto_nhds_unique hr (hz' r h0))).elim
      · exact Btest_to_sim ht h0 hr
    · apply le_of_not_gt
      intro h
      obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real h
      have h0 := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans_lt hr)
      apply not_le_of_gt hr'
      exact iInf_le (fun u : {u : ℝ // Tendsto (Btest T A u) atTop (𝓝 0)} => (u.val:EReal)) ⟨r,Btest_sim ht h0 hr⟩

end Info.Scale
