import Information.FirstInterval
import Information.Interval
noncomputable section
open Finset Filter Topology
namespace Info.Block
open Scale
def exactSize (n : ℕ) := ⌈(2:ℝ)^n*((n:ℝ)*Real.log 6+1)⌉₊

theorem exactSize_pos (n : ℕ) : 0 < exactSize n := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<6)
  exact Nat.ceil_pos.mpr (by positivity)

theorem miss_lt_one (n : ℕ) : (6:ℝ)^n*(1-stepSize n)^exactSize n < 1 := by
  have hl : (n:ℝ)*Real.log 6 < (exactSize n:ℝ)*stepSize n := by
    have he := mul_le_mul_of_nonneg_right (Nat.le_ceil ((2:ℝ)^n*(n*Real.log 6+1)))
      (show 0 ≤ stepSize n by unfold stepSize; positivity)
    rw [mul_comm ((2:ℝ)^n),mul_assoc,stepSize,← mul_pow] at he
    norm_num at he
    unfold exactSize stepSize
    simpa [mul_comm ((2:ℝ)^n)] using (lt_of_lt_of_le (lt_add_one ((n:ℝ)*Real.log 6)) he)
  have hp : 1-stepSize n ≤ Real.exp (-stepSize n) := by
    linarith [Real.add_one_le_exp (-stepSize n)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (step_le n)) hp (exactSize n)) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_log (by norm_num : (0:ℝ)<6),← Real.exp_nat_mul,
    ← Real.exp_add,Real.exp_lt_one_iff]
  linarith

theorem exact_cover (n : ℕ) :
    S n (exactSize n) = 1 ∧ Sim (idChan (Fin (exactSize n))) (W n) := by
  have he : S n (exactSize n) = 1 := by
    obtain ⟨d,hd,_⟩ := best n (exactSize n)
    have h := lower n (exactSize n)
    rw [← hd,rate,le_div_iff₀ (by positivity)] at h
    have hc : (6:ℝ)^n < (covered d).card + 1 := by linarith [miss_lt_one n]
    have hc' : 6^n < (covered d).card + 1 := by exact_mod_cast hc
    refine le_antisymm (unit _ _).2 ?_
    rw [← hd,rate,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_of_lt_succ hc'
  refine ⟨he,?_⟩
  letI : NeZero (exactSize n) := ⟨(exactSize_pos n).ne'⟩
  exact (loss_zero _ _).mp (by rw [simulation _ _ (exactSize_pos n),he,sub_self])

theorem exact_bits {n : ℕ} (hn : 0 < n) :
    bits (exactSize n) ≤ n + 3 + bits n := by
  have h : (exactSize n:ℝ) ≤ (2:ℝ)^(n+3)*n := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
    have he := Real.log_pos (by norm_num : (1:ℝ)<6)
    have hp : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hu : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    unfold exactSize
    apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
    rw [pow_add]
    have hi : n*Real.log 6 + 1 + 1 ≤ (8:ℝ)*n := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 2^n)]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (exactSize_pos n)) h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,show Real.logb 2 2 = 1 by rw [Real.logb,div_self (Real.log_pos (by norm_num)).ne'],mul_one] at hh
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hh

theorem low_exact {h n : ℕ} (hle : h ≤ n) : S n (2^(n-h)) ≤ stepSize h := by
  apply le_trans (upper n _)
  have he : stepSize n = stepSize (n-h) * stepSize h := by
    unfold stepSize
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [he, ← mul_assoc]
  push_cast
  unfold stepSize
  rw [← mul_pow]
  norm_num
end Info.Block
