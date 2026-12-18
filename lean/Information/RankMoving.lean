import Information.RankSibson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! P14. The same family of encoders is optimized separately at each order. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Scale
open scoped Classical Topology
variable {M : ℕ+} (A : Chan) (e : Fin M → A.X) {n : ℕ} {t r : ℝ}

lemma avg_scale {J : Type} [Fintype J] (p : Info.Law J) (c : ℝ) (f : J → ℝ) :
    avg p (fun j => c * f j) = c * avg p f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma rank_moment_code (hr : r ≠ 0) :
    avg (codeLaw A e) (fun a => (Scale.G A e a.1 a.2 : ℝ)^r) =
    (posY A e).mean (fun y => moment (posI A e y) (G (posI A e y)) r) := by
  have h := rank_code_mean A e _ (signed_pow_mono r)
  simp only [Law.mean_smul, avg_scale] at h
  exact mul_left_cancel₀ hr h

lemma moment_identity (hn : 0 < n) (ht : t ≠ 0) :
    Scale.moment A n e t =
    (M.val:ℝ)^(t/(n:ℝ)) * (posY A e).mean
      (fun y => moment (posI A e y) (G (posI A e y)) (-t/(n:ℝ))) := by
  have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [← rank_moment_code A e (div_ne_zero (neg_ne_zero.mpr ht) hn'.ne'), ← avg_scale]
  apply congrArg (avg (codeLaw A e))
  funext a
  have hg : 0 < (Scale.G A e a.1 a.2:ℝ) := Nat.cast_pos.mpr (G_bound A e _ _).1
  rw [Scale.Z, bits, mul_div_left_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    rpow_logb (by norm_num) (by norm_num) (div_pos hM hg), div_rpow hM.le hg.le,
    neg_div,rpow_neg hg.le,div_eq_mul_inv]

lemma objective_identity (hn : 0 < n) (t : ℝ) :
    Scale.objective A n e t = (bits M.val - condCost (posY A e) (posI A e) (-t/(n:ℝ)))/n := by
  have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  by_cases ht : t = 0
  · subst t
    simp only [Scale.objective,condCost,neg_zero,zero_div,if_true]
    rw [← rank_code_mean A e _ log_mono]
    have h (a : Fin M × A.Y) : Z A n e a.1 a.2 =
        (bits M.val - logb 2 (Scale.G A e a.1 a.2)) / n := by
      rw [Z, bits, logb_div hM.ne' (Nat.cast_pos.mpr (G_bound A e _ _).1).ne']
      rfl
    simp_rw [h]
    simp only [avg,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,Info.Law.total,one_mul]
  have hr := div_ne_zero (neg_ne_zero.mpr ht) hn'.ne'
  rw [Scale.objective,if_neg ht,moment_identity A e hn ht,condCost,if_neg hr]
  have hy := (posY A e).mean_pos (fun y => moment_pos (posI A e y) (-t/(n:ℝ)))
  unfold bits
  rw [logb_mul (by positivity) hy.ne', logb_rpow_eq_mul_logb_of_pos hM]
  have alg (x y : ℝ) : (t / n * x + y) / t = (x - y / (-t / n)) / n := by
    rw [div_div_eq_mul_div,div_neg]
    field_simp
    ring
  exact alg _ _

lemma moving_fixed (hn : 0 < n) (ht : t < n) :
    0 ≤ Scale.objective A n e t - Ip A (induced A e) ((n:ℝ)/(n-t)) / n ∧
    Scale.objective A n e t - Ip A (induced A e) ((n:ℝ)/(n-t)) / n ≤ bits (h M.val) / n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hp : 0 < (n:ℝ)/(n-t) := div_pos hn' (sub_pos.mpr ht)
  have hr : 1 + -t/(n:ℝ) = 1/((n:ℝ)/(n-t)) := by
    rw [one_div,inv_div]
    field_simp
    ring
  have hr' : -1 < -t/(n:ℝ) := by rw [lt_div_iff₀ hn']; linarith
  have hd (y : Ypos A e) : Fintype.card (Ipos A e y) ≤ M.val :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have hb := harmonic_rank (posY A e) (posI A e) hr' hd
  rw [objective_identity A e hn, ← code_I A e hp hr, ← sub_div,sub_sub_sub_cancel_left]
  exact ⟨div_nonneg hb.1 hn'.le, div_le_div_of_nonneg_right hb.2 hn'.le⟩

theorem moving (K t : ℝ) {n : ℕ} (hn : 0 < n) (ht : t < n) :
    0 ≤ Gamma A K t n - Chat A (words K n) ((n:ℝ)/(n-t)) / n ∧
    Gamma A K t n - Chat A (words K n) ((n:ℝ)/(n-t)) / n ≤ bits (h (words K n).val) / n := by
  let f := fun e : Fin (words K n) → A.X => Ip A (induced A e) ((n:ℝ)/(n-t))
  change 0 ≤ Gamma A K t n - peak f / n ∧ Gamma A K t n - peak f / n ≤ _
  constructor
  · obtain ⟨e,he⟩ := at_peak f
    rw [he]
    exact (moving_fixed A e hn ht).1.trans (sub_le_sub ((Gamma_max A K t n).2 e) le_rfl)
  · obtain ⟨e,he⟩ := (Gamma_max A K t n).1
    rw [he]
    exact (sub_le_sub le_rfl (div_le_div_of_nonneg_right (le_peak f e) (Nat.cast_nonneg _))).trans
      (moving_fixed A e hn ht).2

lemma harm_words_le {K : ℝ} (hk : 0 ≤ K) {n : ℕ} (hn : 0 < n) :
    h (words K n).val ≤ (K+2) * n := by
  have h1 := h_diff Nat.zero_lt_one (words K n).pos
  rw [Nat.mul_one, h_one] at h1
  have he : log (words K n).val = (⌈(n:ℝ)*K⌉₊:ℝ) * log 2 := by
    change log ((2^⌈(n:ℝ)*K⌉₊ : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hi : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hb : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) hk),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg ⌈(n:ℝ)*K⌉₊)]

theorem moving_error {K : ℝ} (hk : 0 ≤ K) :
    Tendsto (fun n : ℕ => bits (h (words K n).val) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => bits n / n) atTop (𝓝 0) := by
    have hi := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const (log 2)
    simpa only [Function.comp_def, id_eq, bits, logb, zero_div, div_right_comm _ (log 2)] using hi
  have hc : Tendsto (fun n : ℕ => bits (K+2) / n + bits n / n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=bits (K+2)) |>.div_atTop tendsto_natCast_atTop_atTop).add hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · filter_upwards with n
    exact div_nonneg (logb_nonneg (by norm_num) (h_one.symm.le.trans (h_mono (words K n).pos)))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h1 := log_mono _ _ (h_pos (words K n).pos) (harm_words_le hk hn)
    rw [logb_mul (by positivity) (by positivity)] at h1
    exact h1

end Info.Rank
