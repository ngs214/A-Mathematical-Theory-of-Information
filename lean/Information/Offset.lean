import Information.Cuts
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale

def curve (A : SeriesChan) (K t : ℝ) (n : ℕ) := Gamma (A n) K t n
def rankTail (A : SeriesChan) (K r : ℝ) (n : ℕ) := threshold (A n) K r n

variable {K r s t : ℝ} {A : SeriesChan}

theorem exp2_lim {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => (2:ℝ)^(f n)) atTop (𝓝 ((2:ℝ)^x)) := by
  simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact (h.const_mul _).rexp

theorem offset_decay (h : r < s) :
    Tendsto (fun t : ℝ => (2:ℝ)^(t*(r-s))) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => t*((s-r)*Real.log 2)) atTop atTop :=
    tendsto_id.atTop_mul_const (mul_pos (sub_pos.mpr h) (Real.log_pos (by norm_num)))
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).congr'
  filter_upwards with x
  simp only [Function.comp_apply,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

theorem scale_bound {a b q : ℝ} (h : (2:ℝ)^a * q ≤ (2:ℝ)^b) : q ≤ (2:ℝ)^(b-a) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity),mul_comm]
  exact h

theorem rankTail_unit (A : SeriesChan) (K r : ℝ) (n : ℕ) : rankTail A K r n ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨e,he⟩ := (threshold_max (A n) K r n).1
  rw [rankTail,he,rate_avg]
  exact ⟨sum_nonneg fun _ _ => mul_nonneg (Law.nonneg _ _) (by dsimp only; split <;> norm_num),
    Law.avg_le _ _ (fun _ => by split <;> norm_num)⟩

theorem curve_upper (hk : 0 < K) (ht : 0 < t) (hs : r < s)
    (h : Tendsto (rankTail A K r) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, curve A K t n < s := by
  have he := (exp2_lim ((Kround_limit hk.le).const_mul t)).mul h
  have hu := he.const_add ((2:ℝ)^(t*r))
  rw [mul_zero,add_zero] at hu
  have hl := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (mul_lt_mul_of_pos_left hs ht)
  filter_upwards [hu.eventually (gt_mem_nhds hl)] with n hn
  by_contra! hg
  exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hg ht.le)) (((positive_cut (A n) K r n ht).2).trans_lt hn)

theorem curve_lower (ht : 0 < t) (hs : s < r)
    (h : Tendsto (rankTail A K r) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, s < curve A K t n := by
  have hu := h.const_mul ((2:ℝ)^(t*r))
  rw [mul_one] at hu
  have hl := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (mul_lt_mul_of_pos_left hs ht)
  filter_upwards [hu.eventually (lt_mem_nhds hl)] with n hn
  by_contra! hg
  exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hg ht.le)) (lt_of_lt_of_le hn (positive_cut (A n) K r n ht).1)

theorem negative_lower (ht : 0 < t) (hs : s < r)
    (h : Tendsto (rankTail A K r) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, s < curve A K (-t) n := by
  have hu := (h.const_sub 1).const_add ((2:ℝ)^(-t*r))
  rw [sub_self,add_zero] at hu
  have hl := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (mul_lt_mul_of_neg_left hs (neg_lt_zero.mpr ht))
  filter_upwards [hu.eventually (gt_mem_nhds hl)] with n hn
  by_contra! hg
  exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr ht.le))) ((negative_cut (A n) K r n ht).2.trans_lt hn)

theorem rankTail_small {u : ℝ} (ht : 0 < t) (h : ∀ᶠ n in atTop, curve A K t n < u) :
    ∀ᶠ n in atTop, rankTail A K r n ≤ (2:ℝ)^(t*(u-r)) := by
  filter_upwards [h] with n hn
  rw [mul_sub]
  exact scale_bound ((positive_cut (A n) K r n ht).1.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hn.le ht.le)))

theorem missing_small {u : ℝ} (ht : 0 < t) (h : ∀ᶠ n in atTop, u < curve A K (-t) n) :
    ∀ᶠ n in atTop, 1-rankTail A K r n ≤ (2:ℝ)^(t*(r-u)) := by
  filter_upwards [h] with n hn
  rw [show t*(r-u) = -t*u - -t*r by ring]
  exact scale_bound ((negative_cut (A n) K r n ht).1.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left hn.le (neg_nonpos.mpr ht.le))))

theorem bounded_curve (A : SeriesChan) (t : ℝ) (hk : 0 < K) :
    IsBoundedUnder (· ≥ ·) atTop (curve A K t) ∧
    IsBoundedUnder (· ≤ ·) atTop (curve A K t) := by
  refine ⟨isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (Gamma_range _ _ _ _).1),
    isBoundedUnder_of_eventually_le (a:=K+1) ?_⟩
  filter_upwards [(Kround_limit hk.le).eventually (ge_mem_nhds (show K < K+1 by linarith))]
    with n hn
  exact (Gamma_range _ _ _ _).2.trans hn
end Info.Scale
