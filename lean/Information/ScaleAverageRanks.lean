import Information.ScaleProductRanks

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale.Copies
open Info.Rank

variable {M n : ℕ} (S : Source)

theorem copy_size (hM : ∀ y, Fintype.card (S.F y) ≤ M) (n : ℕ) :
    ∀ y, Fintype.card ((copies S n).F y) ≤ M^n := by
  induction n with
  | zero =>
    intro y
    change Fintype.card Unit ≤ M^0
    simp
  | succ n ih =>
    intro y
    change Fintype.card ((copies S n).F y.1 × S.F y.2) ≤ M^(n+1)
    rw [Fintype.card_prod,pow_succ]
    exact Nat.mul_le_mul (ih _) (hM _)

theorem copy_bound (hM : ∀ y, Fintype.card (S.F y) ≤ M) (hn : 0 < n) (r : ℝ) :
    0 ≤ topCost S r - cost (copies S n) r / n ∧
    topCost S r - cost (copies S n) r / n ≤ bits (Rank.h (M^n)) / n := by
  have hb := all_order_bound (copies S n).P (copies S n).A Nat.zero_lt_one r (copy_size S hM n)
  have he : topCost (copies S n) r = target (copies S n).P (copies S n).A r :=
    all_order_sup _ _ _
  rw [← he,topCost_copies,increment_single,Nat.mul_one,Rank.h_one,div_one] at hb
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [show topCost S r - cost (copies S n) r / n =
      (n*topCost S r - cost (copies S n) r) / n by rw [sub_div,mul_div_cancel_left₀ _ hn'.ne']]
  exact ⟨div_nonneg hb.1 hn'.le,div_le_div_of_nonneg_right hb.2 hn'.le⟩

theorem vanishing_harmonic (hM : 0 < M) :
    Tendsto (fun n : ℕ => bits (Rank.h (M^n)) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => bits n / n) atTop (𝓝 0) := by
    have hi := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const (log 2)
    simpa only [Function.comp_def,id_eq,bits,logb,zero_div,div_right_comm _ (log 2)] using hi
  have ht := hl.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (logb_nonneg one_lt_two (Rank.h_one.symm.le.trans (Rank.h_mono (pow_pos hM n))))
    (Nat.cast_nonneg _)) ?_ ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1+log M)),eventually_gt_atTop (0:ℕ)] with n hc hn
  apply log_linear_bound hn hc (Rank.h_pos (pow_pos hM n))
  have hh := Rank.h_diff Nat.zero_lt_one (pow_pos hM n)
  rw [Nat.mul_one,Rank.h_one,Nat.cast_pow,log_pow] at hh
  linarith [Nat.one_le_cast (α:=ℝ) |>.mpr hn]

theorem copy_error (r : ℕ → ℝ) :
    Tendsto (fun n => topCost S (r n) - cost (copies S n) (r n) / n) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := Rank.card_bound (F:=S.F)
  refine squeeze_zero' ?_ ?_ (vanishing_harmonic hM)
  · exact (eventually_gt_atTop (0:ℕ)).mono fun n hn => (copy_bound S hb hn (r n)).1
  · exact (eventually_gt_atTop (0:ℕ)).mono fun n hn => (copy_bound S hb hn (r n)).2

theorem copy_limit (r : ℝ) :
    Tendsto (fun n => cost (copies S n) r/n) atTop (𝓝 (topCost S r)) := by
  simpa using (copy_error S (fun _ => r)).const_sub (topCost S r)

def logMoment (S : Source) (r : ℝ) :=
  bits (S.P.mean fun y => Rank.moment (S.A y) (Rank.G (S.A y)) r)

theorem logMoment_eq {r : ℝ} (hr : r ≠ 0) : logMoment S r = r*cost S r := by
  rw [cost,condCost,if_neg hr,mul_div_cancel₀ _ hr]
  rfl

theorem logMoment_limit {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun n => logMoment (copies S n) r/n) atTop (𝓝
      (if -1 < r then r*arimoto S.P S.A r else bits (Binf S))) := by
  have hh := (copy_limit S r).const_mul r
  have he : r*topCost S r = if -1 < r then r*arimoto S.P S.A r else bits (Binf S) := by
    have h1 : topCost S r = target S.P S.A r := all_order_sup _ _ _
    rw [h1]
    split
    · next h => rw [target,if_pos h]
    · next h => rw [target_low _ _ (le_of_not_gt h),mul_div_cancel₀ _ hr]; rfl
  rw [he] at hh
  exact hh.congr fun n => by rw [logMoment_eq _ hr,mul_div_assoc]

theorem offset_bound {t : ℝ} (hn : 0 < n) (ht : t < n)
    (hM : ∀ y, Fintype.card (S.F y) ≤ M) :
    1 / (1 + -t / n) = (n:ℝ)/(n-t) ∧ 1 + -t / n = 1 - t / n ∧
    0 ≤ arimoto S.P S.A (-t/n) - cost S (-t/n) ∧
    arimoto S.P S.A (-t/n) - cost S (-t/n) ≤ bits (Rank.h M) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : -1 < -t / n := by rw [lt_div_iff₀ hn']; linarith
  refine ⟨?_,by rw [neg_div,sub_eq_add_neg],harmonic_rank S.P S.A hr hM⟩
  rw [one_div,← inv_div]
  field_simp
  ring

end Info.Scale.Copies
