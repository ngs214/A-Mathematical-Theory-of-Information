import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real Finset
namespace Info.Rank.Bsc
lemma remainder {t : ℝ} (ht : |t| ≤ 1/2) :
    |t + t^2/2 + t^3/3 + log (1-t)| ≤ 2*t^4 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |t| < 1 by linarith) 3
  norm_num [sum_range_succ] at h
  refine h.trans ?_
  rw [show |t|^4 = t^4 from Even.pow_abs (by decide : Even 4) t]
  rw [div_le_iff₀ (by linarith : 0 < 1-|t|)]
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^4 by positivity)]

theorem fourth {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4) :
    |(1/2+a)*logb 2 (1+2*a)+(1/2-a)*logb 2 (1-2*a) - 2*a^2/log 2| ≤
    40*a^4/log 2 := by
  have e := abs_le.mp (remainder (t:=(2*a)) (by rw [abs_of_pos (by positivity)];linarith))
  have f := abs_le.mp (remainder (t:=-(2*a)) (by rw [abs_neg,abs_of_pos (by positivity)];linarith))
  rw [sub_neg_eq_add] at f
  have l : 0 < log 2 := log_pos (by norm_num)
  rw [logb,logb,← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,abs_div,abs_of_pos l,
    div_le_div_iff_of_pos_right l,abs_le]
  have hn : 0 < 1/2 - a := by linarith
  have hp : 0 < 1/2 + a := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e.1 hn.le,
      mul_le_mul_of_nonneg_left f.1 hp.le,show 0 ≤ a^4 by positivity]
  linarith only [mul_le_mul_of_nonneg_left e.2 hn.le,
    mul_le_mul_of_nonneg_left f.2 hp.le,show 0 ≤ a^4 by positivity]
end Info.Rank.Bsc
