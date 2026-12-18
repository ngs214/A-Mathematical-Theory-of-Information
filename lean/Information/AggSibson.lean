import Information.AggEndpoint
import Information.ScaleSibson
noncomputable section
open Real Finset
open scoped Classical
namespace Info.Agg
open Scale

variable (A : Chan) (P : Law A.X) (y : A.Y)

def bayes : Law A.X :=
  if h : 0 < out A P y then
    { p := fun x => P.p x * (A.W x).p y / out A P y
      nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg _) ((A.W x).nonneg y)) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else P

theorem joint (x : A.X) : out A P y * (bayes A P y).p x = P.p x * (A.W x).p y := by
  have hn (i : A.X) := mul_nonneg (P.nonneg i) ((A.W i).nonneg y)
  by_cases h : 0 < out A P y
  · simp [bayes,h,mul_div_cancel₀ _ h.ne']
  · have e := le_antisymm (le_of_not_gt h) (sum_nonneg (fun i _ => hn i))
    rw [e,zero_mul]
    exact le_antisymm (hn x) ((single_le_sum (fun i _ => hn i) (mem_univ x)).trans e.le)

theorem post_power {r : ℝ} (hr : 0 < r) :
    out A P y ^ r * zFinite (bayes A P y) P r = ∑ x, P.p x * (A.W x).p y ^ r := by
  have hn : 0 ≤ out A P y := sum_nonneg fun i _ => mul_nonneg (P.nonneg _) ((A.W i).nonneg _)
  rw [zFinite,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← mul_rpow hn ((bayes A P y).nonneg x),joint]
  rcases (P.nonneg x).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_rpow hr.ne',zero_mul,zero_mul]
  rw [mul_rpow h.le ((A.W x).nonneg y),mul_right_comm,← rpow_add h,add_sub_cancel,rpow_one]

theorem post_Psi {r : ℝ} (hr : 0 < r) :
    (∑ y, out A P y * zFinite (bayes A P y) P r ^ (1/r)) = Psi A P r := by
  refine sum_congr rfl fun y _ => ?_
  have hn : 0 ≤ out A P y := sum_nonneg fun i _ => mul_nonneg (P.nonneg _) ((A.W i).nonneg _)
  have hz : 0 ≤ zFinite (bayes A P y) P r := sum_nonneg fun i _ =>
    mul_nonneg (rpow_nonneg ((bayes A P y).nonneg i) _) (rpow_nonneg (P.nonneg i) _)
  rw [← post_power A P y hr,mul_rpow (rpow_nonneg hn _) hz,← rpow_mul hn,
    mul_one_div_cancel hr.ne',rpow_one]

end Info.Agg
