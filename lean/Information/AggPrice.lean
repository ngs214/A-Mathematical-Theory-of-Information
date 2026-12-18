import Information.AggInsert
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Filter Topology Real MeasureTheory Set
namespace Info.Agg

def psi (s u : ℝ) := min 1 (s * (2:ℝ)^(-u))

theorem price_identity (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 ≤ s) :
    a * psi s (logb 2 (a/b)) = min a (s*b) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_mul,min_eq_left (mul_nonneg hs hb.le)]
  · rw [psi,mul_min_of_nonneg _ _ ha,mul_one,rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      rpow_logb (by norm_num) (by norm_num) (div_pos h hb)]
    congr 1
    field_simp

theorem curve_identity (A : Jobs) (s : ℝ) (hs : 0 ≤ s) :
    curve A s = (A.map (fun x => x.weight * psi s (logb 2 (odds x)))).sum := by
  unfold curve
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact (price_identity _ _ _ x.nonneg x.pos hs).symm

theorem psi_anti {u v : ℝ} (h : v ≤ u) {s : ℝ} (hs : 0 ≤ s) : psi s u ≤ psi s v :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)) hs)

theorem psi_lip_aux {u v : ℝ} (h : v ≤ u) {s : ℝ} (hs : 0 ≤ s) :
    |psi s v - psi s u| ≤ log 2 * |u-v| := by
  have hk : (2:ℝ)^(v-u) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (sub_nonpos.mpr h)
  have ht : (2:ℝ)^(v-u) * psi s v ≤ psi s u := by
    rw [psi,psi,mul_min_of_nonneg _ _ (by positivity),mul_one]
    apply min_le_min hk
    rw [mul_left_comm,← rpow_add (by norm_num : (0:ℝ)<2),show v-u + -v = -u by ring]
  have hz := mul_le_mul_of_nonneg_left (show psi s v ≤ 1 from min_le_left _ _)
    (sub_nonneg.mpr hk)
  rw [abs_of_nonneg (sub_nonneg.mpr (psi_anti h hs)),abs_of_nonneg (sub_nonneg.mpr h)]
  have he : log 2 * (v-u) + 1 ≤ (2:ℝ)^(v-u) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_one_le_exp _
  linarith

theorem psi_lipschitz (u v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |psi s v - psi s u| ≤ log 2 * |u-v| := by
  rcases le_total v u with h|h
  · exact psi_lip_aux h hs
  · rw [abs_sub_comm,abs_sub_comm u]
    exact psi_lip_aux h hs

def tail (u : ℝ) := (Iic u).indicator (fun t : ℝ => exp (log 2*t) / exp (log 2*u))

theorem tail_integrable (u : ℝ) : Integrable (tail u) := by
  unfold tail
  apply IntegrableOn.integrable_indicator _ measurableSet_Iic
  exact (integrableOn_exp_mul_Iic (log_pos (by norm_num : (1:ℝ)<2)) u).div_const _

theorem tail_integral (u : ℝ) : (∫ t : ℝ, tail u t) = 1 / log 2 := by
  rw [tail,integral_indicator measurableSet_Iic,integral_div,
    integral_exp_mul_Iic (log_pos (by norm_num : (1:ℝ)<2))]
  field_simp [(exp_pos (log 2*u)).ne']
  ring

theorem half (u t : ℝ) :
    psi ((2:ℝ)^t) u = tail u t + (Ioi u).indicator (fun _ => (1:ℝ)) t := by
  rw [psi,← rpow_add (by norm_num : (0:ℝ)<2),← sub_eq_add_neg]
  by_cases h : t ≤ u
  · rw [tail,indicator_of_mem (show t ∈ Iic u from h),
      indicator_of_not_mem (show t ∉ Ioi u from not_lt.mpr h),add_zero]
    have hh : (2:ℝ)^(t-u) ≤ 1 := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (sub_nonpos.mpr h)
    rw [min_eq_right hh,rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_sub,exp_sub]
  · rw [tail,indicator_of_not_mem (show t ∉ Iic u from h),
      indicator_of_mem (show t ∈ Ioi u from not_le.mp h),zero_add]
    exact min_eq_left (one_le_rpow (by norm_num) (sub_nonneg.mpr (not_le.mp h).le))

theorem diff_half {u v : ℝ} (h : v ≤ u) :
    (fun t : ℝ => psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) =
    fun t => tail v t - tail u t + (Ioc v u).indicator (fun _ => (1:ℝ)) t := by
  funext t
  rw [half,half]
  simp only [Set.indicator,mem_Ioi,mem_Ioc]
  split_ifs <;> first | linarith | (exfalso; rename_i h1 h2 h3; apply h3; exact ⟨h1,not_lt.mp h2⟩)



theorem signed_aux {u v : ℝ} (h : v ≤ u) :
    Integrable (fun t : ℝ => psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) ∧
    (∫ t : ℝ, psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) = u - v := by
  have hi : Integrable ((Ioc v u).indicator (fun _ => (1:ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioc,integrableOn_const,Real.volume_Ioc]
    exact Or.inr ENNReal.ofReal_lt_top
  rw [diff_half h]
  have hd : Integrable (fun t => tail v t - tail u t) := (tail_integrable v).sub (tail_integrable u)
  refine ⟨hd.add hi,?_⟩
  rw [integral_add hd hi,integral_sub (tail_integrable v) (tail_integrable u),
    tail_integral,tail_integral,sub_self,zero_add,integral_indicator measurableSet_Ioc,
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one]

theorem signed (u v : ℝ) :
    Integrable (fun t : ℝ => psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) ∧
    (∫ t : ℝ, psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) = u - v := by
  rcases le_total v u with h|h
  · exact signed_aux h
  · obtain ⟨hi,he⟩ := signed_aux h
    have e : (fun t : ℝ => psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u) =
        (fun t : ℝ => -(psi ((2:ℝ)^t) u - psi ((2:ℝ)^t) v)) := by
      funext t; rw [neg_sub]
    rw [e]
    refine ⟨hi.neg,?_⟩
    rw [integral_neg,he,neg_sub]

theorem isometry (u v : ℝ) :
    (∫ t : ℝ, |psi ((2:ℝ)^t) v - psi ((2:ℝ)^t) u|) = |u - v| := by
  rcases le_total v u with h|h
  · simp only [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (psi_anti h (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)))]
    exact (signed u v).2
  · simp only [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (psi_anti h (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))),
      neg_sub]
    exact (signed v u).2

end Info.Agg
