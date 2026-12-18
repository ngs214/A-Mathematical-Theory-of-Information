import Information.ScaleTwoBranches

noncomputable section
open Finset Real Filter Topology Sum
open scoped Classical
namespace Info.Scale
variable {R S T K t u : ℝ} {n : ℕ} (hu : u ∈ Set.Icc (0:ℝ) 1)

theorem branch_Dp (ht : 0 < t) (hn : t < n) :
    Dp (branchSeries R S u hu n) ((n:ℝ)/(n-t)) =
    (labels R n).val + (1+u*((2:ℝ)^(t*rate (labels S) n)-1))^((n:ℝ)/t) := by
  have hn' := ht.trans hn
  have hp : 1 < (n:ℝ)/(n-t) := (one_lt_div (sub_pos.mpr hn)).mpr (sub_lt_self _ ht)
  have he := erasing_capacity (labels S n) hu hp
  have hs : 1 - 1/((n:ℝ)/(n-t)) = t/n := by
    rw [one_div,inv_div]
    field_simp
  rw [hs] at he
  have hf : ((labels S n).val:ℝ)^(t/(n:ℝ)) = (2:ℝ)^(t*rate (labels S) n) := by
    rw [rate, bits,show t*(logb 2 (labels S n).val/n) =
      logb 2 (labels S n).val * (t/n) by ring,Real.rpow_mul zero_le_two,
      rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr (labels S n).pos)]
  rw [hf] at he
  rw [branchSeries,branches,Dp_direct _ _ (zero_lt_one.trans hp),
    Dp_ref _ (zero_lt_one.trans hp),← he,← Real.rpow_mul (Dp_pos _ _).le,
    show t/(n:ℝ)*(n/t) = 1 by field_simp,rpow_one]

theorem floor_rate_le (hr : 0 ≤ R) (hn : 0 < n) : rate (labels R) n ≤ R := by
  rw [rate_floor,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm R]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)

theorem branch_bound (hr : 0 ≤ R) (hrs : R ≤ S) (hs : S ≤ 2*R)
    (hb : u ≤ (1+(2:ℝ)^(T*R))⁻¹) (ht : 0 < t) (ht' : t ≤ T) (hn : t < n) :
    Cp (branchSeries R S u hu n) ((n:ℝ)/(n-t)) ≤ n*R + 1 := by
  have hn' := ht.trans hn
  let x := (2:ℝ)^(t*R)
  have hx : 1 ≤ x := Real.one_le_rpow one_le_two (mul_nonneg ht.le hr)
  have hu' : u*(x+1) ≤ 1 := by
    rw [← le_div_iff₀ (by linarith : 0 < x+1),one_div]
    rw [← one_div] at hb
    rw [← one_div]
    exact hb.trans (one_div_le_one_div_of_le (by linarith : 0 < x+1)
      (show x+1 ≤ 1+(2:ℝ)^(T*R) from by
        rw [add_comm]
        exact add_le_add_left (rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right ht' hr)) _))
  let b := (2:ℝ)^(t*rate (labels S) n)
  have h1 : b ≤ x*x := by
    rw [show x*x = (2:ℝ)^(t*(2*R)) by unfold x;rw [← Real.rpow_add zero_lt_two];congr 1;ring]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
      ((floor_rate_le (hr.trans hrs) (Nat.cast_pos.mp hn')).trans hs) ht.le)
  have he : 1 + u*(b-1) ≤ x := by
    linarith [mul_le_mul_of_nonneg_left h1 hu.1,
      mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hx)]
  have h2 : 0 ≤ 1+u*(b-1) := by
    have hb' : 0 ≤ b := Real.rpow_nonneg zero_le_two _
    linarith [hu.2,mul_nonneg hu.1 hb']
  have h3 := Real.rpow_le_rpow h2 he (div_pos hn' ht).le
  unfold x at h3
  rw [← Real.rpow_mul zero_le_two,show t*R*(n/t) = (n:ℝ)*R by field_simp;ring] at h3
  have h4 : ((labels R n).val:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
    rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr (labels R n).pos)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [← show bits _ = logb 2 (labels R n).val from rfl,labels,powTwo_bits]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr)
  rw [← Real.rpow_le_rpow_left_iff one_lt_two]
  change Dp _ _ ≤ _
  rw [branch_Dp _ ht hn,Real.rpow_add zero_lt_two,rpow_one]
  change (labels R n).val+(1+u*(b-1))^((n:ℝ)/t) ≤ _
  linarith

theorem branch_prefix (hr : 0 ≤ R) (hk : R ≤ K) (hn : 0 < n) :
    threshold (branchSeries R S u hu n) K (rate (labels R) n) n = 1 ∧
    ∃ e : Fin (words K n) → (branchSeries R S u hu n).X,
      atRate (branchSeries R S u hu n) n e (rate (labels R) n) = 1 := by
  have h1 : words (rate (labels R) n) n = labels R n := by
    rw [words,rate_floor,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',Nat.ceil_natCast]
    rfl
  have h2 : J (labels R n) ≤ branchSeries R S u hu n := plus_ge _ _
  have h3 := (err_zero _ _).mpr h2
  rw [err,pm_loss,sub_eq_zero] at h3
  have h4 := rank_lower (branchSeries R S u hu n) hn ((floor_rate_le hr hn).trans hk)
  rw [h1,← h3] at h4
  have he := ((rankTail_unit (branchSeries R S u hu) K (rate (labels R) n) n).2).antisymm h4
  obtain ⟨e,h⟩ := (threshold_max (branchSeries R S u hu n) K (rate (labels R) n) n).1
  exact ⟨he,e,h.symm.trans he⟩

theorem branch_Gamma (hr : 0 ≤ R) (hrs : R ≤ S) (hs : S ≤ 2*R) (hk : S ≤ K)
    (hb : u ≤ (1+(2:ℝ)^(T*R))⁻¹) (ht : 0 < t) (ht' : t ≤ T) (hn : t < n) :
    rate (labels R) n ≤ Gamma (branchSeries R S u hu n) K t n ∧
    Gamma (branchSeries R S u hu n) K t n ≤ R + (1+bits (Rank.h (words K n).val))/n := by
  let A := branchSeries R S u hu n
  have hn' := ht.trans hn
  have hm := Nat.cast_pos.mp hn'
  constructor
  · have he := (positive_cut A K (rate (labels R) n) n ht).1
    rw [(branch_prefix hu (S:=S) hr (hrs.trans hk) hm).1,mul_one] at he
    exact le_of_mul_le_mul_left ((Real.rpow_le_rpow_left_iff one_lt_two).mp he) ht
  · have hg := (Rank.moving A K t hm hn).2
    have hh := div_le_div_of_nonneg_right
      ((Chat_le A (words K n) (div_pos hn' (sub_pos.mpr hn))).trans
        (branch_bound hu hr hrs hs hb ht ht' hn)) hn'.le
    rw [add_div,mul_div_cancel_left₀ _ hn'.ne'] at hh
    rw [add_div]
    change Gamma A K t n ≤ _
    linarith

theorem bounded_tests (hr : 0 < R) (hrs : R < S) (hs : S < min K (2*R))
    (_hT : 0 < T) (hu0 : 0 < u) (hb : u ≤ (1+(2:ℝ)^(T*R))⁻¹) :
    Ctx (branchSeries R S u hu) = (R:EReal) ∧
    Csim (branchSeries R S u hu) = (S:EReal) ∧
    ∀ t, 0 < t → t ≤ T → Tendsto (curve (branchSeries R S u hu) K t) atTop (𝓝 R) := by
  have hu1 : u < 1 := hb.trans_lt (inv_lt_one_of_one_lt₀ (by
    linarith [Real.rpow_pos_of_pos zero_lt_two (T*R)]))
  obtain ⟨hk,hs'⟩ := lt_min_iff.mp hs
  refine ⟨branch_tx hu hr.le hu1,branch_sim_rate hu hr.le hrs.le hu0,?_⟩
  intro t ht ht'
  have he := (Rank.moving_error (hr.trans (hrs.trans hk)).le).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hh := he.const_add R
  rw [zero_add,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate_labels hr.le) hh
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)] with n hn
    exact (branch_Gamma hu hr.le hrs.le hs'.le hk.le hb ht ht' hn).1
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)] with n hn
    rw [add_comm (_ / _) (1/_),← add_div]
    exact (branch_Gamma hu hr.le hrs.le hs'.le hk.le hb ht ht' hn).2

theorem bounded_example (hr : 0 < R) (hk : R < K) (hT : 0 < T) :
    ∃ (S u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1),
      R < S ∧ S < min K (2*R) ∧ 0 < u ∧ u ≤ (1+(2:ℝ)^(T*R))⁻¹ ∧
      Ctx (branchSeries R S u hu) = (R:EReal) ∧
      Csim (branchSeries R S u hu) = (S:EReal) ∧
      ∀ t, 0 < t → t ≤ T → Tendsto (curve (branchSeries R S u hu) K t) atTop (𝓝 R) := by
  obtain ⟨S,h1,h2⟩ := exists_between (lt_min hk (by linarith : R < 2*R))
  have hp := Real.rpow_pos_of_pos zero_lt_two (T*R)
  have hu : 0 < (1+(2:ℝ)^(T*R))⁻¹ := by positivity
  have hg : (1+(2:ℝ)^(T*R))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨S,_,⟨hu.le,hg⟩,h1,h2,hu,le_rfl,bounded_tests _ hr h1 h2 hT hu le_rfl⟩

end Info.Scale
