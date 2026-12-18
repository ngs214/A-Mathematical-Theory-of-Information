import Information.RankBranch

/-! P8. Extend by one prior-average state and differentiate the actual
    weighted overlap along the reference ray through each supported state. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
variable (p : Info.Law X) (K : Channel X Y)

def reference : Info.Law Y where
  p := mass p.p K
  nonneg := mass_nn p.nonneg K
  total := by
    unfold mass
    rw [sum_comm]
    simp [← mul_sum, Info.Law.total]

def extend : Channel (Option X) Y
  | none => reference p K
  | some x => K x

def rayWeight (i : X) (s : ℝ) : Option X → ℝ
  | none => s
  | some x => if x=i then 1-s else 0

def ray (i : X) (s : ℝ) := hell (extend p K) (rayWeight i s)
def smoothRay (i : X) (s : ℝ) :=
  ∑ y, if (K i).p y = 0 then 0 else
    (K i).p y * ((reference p K).p y / (K i).p y)^s

lemma reference_pos {i : X} (hi : 0 < p.p i) {y : Y} (hy : (K i).p y ≠ 0) :
    0 < (reference p K).p y :=
  (mul_pos hi (lt_of_le_of_ne ((K i).nonneg y) (Ne.symm hy))).trans_le (mass_ge p.nonneg K y i)

lemma ray_eq (i : X) {s : ℝ} (hs : s < 1) :
    ray p K i s = smoothRay p K i s := by
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_option]
  have he : ∏ x : X, ((extend p K (some x)).p y)^rayWeight i s (some x) = ((K i).p y)^(1-s) := by
    rw [prod_eq_single i]
    · simp [extend, rayWeight]
    · intro x _ hx
      simp [rayWeight,hx]
    · simp
  rw [he]
  change ((reference p K).p y)^s * _ = _
  split
  · rename_i e
    rw [e, zero_rpow (sub_pos.mpr hs).ne', mul_zero]
  · rename_i e
    have hp := lt_of_le_of_ne ((K i).nonneg y) (Ne.symm e)
    rw [rpow_sub hp, rpow_one, div_rpow ((reference p K).nonneg _) hp.le]
    ring

lemma ray_zero (i : X) : ray p K i 0 = 1 := by
  rw [ray_eq p K i zero_lt_one, smoothRay]
  simp only [rpow_zero, mul_one]
  refine Eq.trans ?_ (K i).total
  exact sum_congr rfl fun j _ => by split <;> simp_all

def rowKL (i : X) := ∑ y, (K i).p y * logb 2 ((K i).p y / (reference p K).p y)

lemma smooth_slope {i : X} (hi : 0 < p.p i) :
    HasDerivAt (smoothRay p K i) (-(rowKL p K i) * log 2) 0 := by
  unfold rowKL smoothRay
  rw [← sum_neg_distrib, sum_mul]
  apply HasDerivAt.sum
  intro y _
  by_cases hz : (K i).p y = 0
  · simp [hz,hasDerivAt_const]
  have hu := lt_of_le_of_ne ((K i).nonneg y) (Ne.symm hz)
  have hv := reference_pos p K hi hz
  have h := ((hasDerivAt_const (0:ℝ) ((reference p K).p y / (K i).p y)).rpow (hasDerivAt_id' (0:ℝ)) (div_pos hv hu)).const_mul ((K i).p y)
  simp only [if_neg hz]
  convert h using 1
  simp [logb, log_div hu.ne' hv.ne',log_div hv.ne' hu.ne']
  have hl : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

lemma ray_slope {i : X} (hi : 0 < p.p i) :
    HasDerivAt (ray p K i) (-(rowKL p K i) * log 2) 0 := by
  apply (smooth_slope p K hi).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1)] with s hs
  exact ray_eq p K i hs

variable (J : Channel X Z)

def retained (i : X) (s : ℝ) :=
  if ray p K i s = 0 then 1 else ray p J i s / ray p K i s

def L (i : X) (s : ℝ) := -logb 2 (retained p K J i s)

lemma L_slope {i : X} (hi : 0 < p.p i) :
    HasDerivAt (L p K J i) (rowKL p J i - rowKL p K i) 0 := by
  have hK := ray_slope p K hi
  have hJ := ray_slope p J hi
  have hc : ray p K i 0 ≠ 0 := by rw [ray_zero]; norm_num
  have ee : retained p K J i =ᶠ[𝓝 0] ray p J i / ray p K i := by
    filter_upwards [hK.continuousAt.eventually_ne hc] with s hs
    simp [retained,hs]
  have he := (hJ.div hK hc).congr_of_eventuallyEq ee
  have hz : retained p K J i 0 = 1 := by simp [retained,ray_zero]
  have hl := ((he.log (by rw [hz]; norm_num)).div_const (log 2)).neg
  unfold L logb
  convert hl using 1
  rw [hz,ray_zero,ray_zero]
  have hp : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

end Info.Rank
