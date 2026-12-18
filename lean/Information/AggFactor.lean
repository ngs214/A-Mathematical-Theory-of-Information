import Information.AggIncrement
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} [Fintype X] [Nonempty X] {F : Exp X → ℝ}
variable {x y : ℝ} {a b : Col X}

def axis (i : X) (x : ℝ) : Col X := fun j => if i = j then x else 1

def factor (F : Exp X → ℝ) (i : X) (x : ℝ) := H F (ray (axis i x))

def weight (F : Exp X → ℝ) (i : X) := logb 2 (factor F i 2)

def guardSet (F : Exp X → ℝ) : Set X := {i | factor F i 0 = 0}

omit [Fintype X] [Nonempty X] in
theorem axis_nn (i : X) (hx : 0 ≤ x) : NN (axis i x) := by
  intro j
  unfold axis
  split <;> simp [hx]

theorem Score.ray_mul (h : Score F) (ha : NN a) (hb : NN b) :
    H F (ray (a*b)) = H F (ray a) * H F (ray b) := by
  rw [← cut_ray ha,h.H_cut (valid_ray hb) ha,mul_comm]

theorem Score.factor_mul (h : Score F) (i : X) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    factor F i (x*y) = factor F i x * factor F i y := by
  have e : axis i (x*y) = axis i x * axis i y := by
    funext j
    by_cases hj : i = j <;> simp [axis,hj]
  rw [factor,e,h.ray_mul (axis_nn i hx) (axis_nn i hy)]
  rfl

theorem Score.factor_one (h : Score F) (i : X) : factor F i 1 = 1 := by
  have he : axis i 1 = 1 := by funext j; simp [axis]
  rw [factor,he,h.H_unit]

theorem Score.factor_nn (h : Score F) (i : X) (hx : 0 ≤ x) : 0 ≤ factor F i x :=
  h.H_nn (valid_ray (axis_nn i hx))

theorem Score.factor_pos (h : Score F) (i : X) (hx : 0 < x) : 0 < factor F i x := by
  apply (h.factor_nn i hx.le).lt_of_ne
  intro e
  have hh := h.factor_mul i hx.le (inv_nonneg.mpr hx.le)
  rw [mul_inv_cancel₀ hx.ne',h.factor_one,← e,zero_mul] at hh
  exact one_ne_zero hh

theorem Score.factor_le (h : Score F) (i : X) (hx : 0 ≤ x) (hu : x ≤ 1) :
    factor F i x ≤ 1 := by
  have he : ∀ j, axis i x j ≤ 1 := by intro j; unfold axis; split <;> simp [hu]
  rw [factor,← sig_fill _ (axis_nn i hx) he,h.H_sig]
  exact (h.bound _).2

theorem Score.factor_mono (h : Score F) (i : X) (hx : 0 ≤ x) (he : x ≤ y) (hy : 0 < y) :
    factor F i x ≤ factor F i y := by
  have hd := div_nonneg hx hy.le
  calc
    _ = factor F i (x/y*y) := by rw [div_mul_cancel₀ _ hy.ne']
    _ = _ := h.factor_mul i hd hy.le
    _ ≤ factor F i y := mul_le_of_le_one_left (h.factor_nn i hy.le)
      (h.factor_le i hd ((div_le_one hy).mpr he))

theorem Score.weight_nn (h : Score F) (i : X) : 0 ≤ weight F i :=
  logb_nonneg (by norm_num) ((h.factor_one i).symm.le.trans
    (h.factor_mono i zero_le_one (by norm_num) (by norm_num)))

theorem Score.factor_power (h : Score F) (i : X) (hx : 0 < x) :
    factor F i x = x ^ weight F i := by
  let g : Agg.W → ℝ := fun z => logb 2 (factor F i z.val)
  have he : ∀ u v, g (Agg.times u v) = g u + g v := by
    intro u v
    simp only [g,Agg.times,h.factor_mul i u.property.le v.property.le,
      logb_mul (h.factor_pos i u.property).ne' (h.factor_pos i v.property).ne']
  have hb : Agg.Near g := by
    refine ⟨weight F i,?_⟩
    filter_upwards [gt_mem_nhds (show (1:ℝ)<2 by norm_num)] with t ht
    intro ht'
    exact logb_le_logb_of_le (by norm_num) (h.factor_pos i ht')
      (h.factor_mono i ht'.le (le_of_lt ht) (by norm_num))
  have k : logb 2 (factor F i x) = weight F i * logb 2 x := Agg.logHomo he hb ⟨x,hx⟩
  rw [← logb_rpow_eq_mul_logb_of_pos hx] at k
  rw [← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (h.factor_pos i hx),k,
    rpow_logb (by norm_num) (by norm_num) (rpow_pos_of_pos hx _)]

theorem Score.zero_or_one (h : Score F) (i : X) :
    factor F i 0 = 0 ∨ factor F i 0 = 1 := by
  have k := h.factor_mul i (le_refl (0:ℝ)) (le_refl (0:ℝ))
  rw [zero_mul] at k
  exact mul_eq_zero.mp (show factor F i 0 * (factor F i 0 - 1) = 0 by linarith)
    |>.imp_right sub_eq_zero.mp

theorem Score.guard (h : Score F) {i : X} (hi : i ∉ guardSet F) :
    weight F i = 0 ∧ factor F i 0 = 1 := by
  have e := (h.zero_or_one i).resolve_left hi
  have k := h.factor_mul i (le_refl (0:ℝ)) (show (0:ℝ)≤2 by norm_num)
  rw [zero_mul,e,one_mul] at k
  exact ⟨by rw [weight,← k,logb_one],e⟩

end Info.Obs
