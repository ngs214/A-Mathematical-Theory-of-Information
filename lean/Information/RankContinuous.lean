import Information.RankFinite

/-! Continuous extensions at zero of the rank cost and Arimoto entropy. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

lemma extend_zero (f : ℝ → ℝ) (h : f 0 = 0) (d : ℝ) (hd : HasDerivAt f d 0) :
    ContinuousAt (fun r => if r = 0 then d else f r / r) 0 := by
  rw [← continuousWithinAt_univ,← continuousWithinAt_diff_self,Set.diff_eq,Set.univ_inter]
  unfold ContinuousWithinAt
  simp only [if_true]
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field,h,sub_zero,sub_zero,if_neg (show r ≠ 0 from hr)]

lemma derivative_mean (a : Law I) (f : I → ℝ → ℝ) (d : I → ℝ)
    (h : ∀ i, HasDerivAt (f i) (d i) 0) :
    HasDerivAt (fun r => a.mean (fun i => f i r)) (a.mean d) 0 :=
  HasDerivAt.sum (u:=univ) fun i _ => (h i).const_mul (a i)

lemma derivative_moment (a : Law I) (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    HasDerivAt (moment a g) (a.mean (fun i => log (g i))) 0 := by
  refine derivative_mean a (fun i r => g i ^ r) _ fun i => ?_
  simpa using (hasDerivAt_const (0:ℝ) (g i)).rpow (hasDerivAt_id' 0) (hg i)

lemma derivative_log2 (f : ℝ → ℝ) (hf : f 0 = 1) (d : ℝ)
    (h : HasDerivAt f d 0) :
    HasDerivAt (fun r => logb 2 (f r)) (d/log 2) 0 := by
  simpa only [hf,div_one,logb] using (h.log (by rw [hf];norm_num)).div_const (log 2)

lemma derivative_V (a : Law I) :
    HasDerivAt (V a) (a.mean (fun i => -log (a i))) 0 := by
  have hd : HasDerivAt (fun r : ℝ => 1/(1+r)) (-1) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).div ((hasDerivAt_id' 0).const_add 1) (by norm_num)
  have hp : HasDerivAt (psum a) (a.mean (fun i => -log (a i))) 0 := by
    apply HasDerivAt.sum (A:=fun i r => (a i) ^ (1/(1+r))) (A':=fun i => a i * -log (a i))
    intro i _
    simpa using (hasDerivAt_const (0:ℝ) (a i)).rpow hd (a.pos i)
  have h0 : psum a 0 = 1 := by simp [psum,a.total]
  simpa only [V,h0,add_zero,mul_one,sub_self,rpow_zero,log_one,mul_zero] using
    hp.rpow ((hasDerivAt_id' 0).const_add 1) (psum_pos _ _)

theorem cost_continuous (a : Law I) : ContinuousAt (C a) 0 := by
  have h0 : moment a (G a) 0 = 1 := by simp [moment,Law.mean_const]
  have hd := derivative_log2 _ h0 _ (derivative_moment a _ (Sorted.pos _))
  unfold C
  refine extend_zero _ (by simp [h0]) _ ?_
  simpa only [← Law.mean_div,logb] using hd

theorem cost_doubling (a : Law I) (b : Law J)
    (h : a.mean (G a) = 2 * b.mean (G b)) : C a 1 = 1 + C b 1 := by
  have hb : 0 < b.mean (G b) := b.mean_pos (Sorted.pos _)
  have he : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
  simp [C,moment,h,logb_mul (by norm_num : (2:ℝ) ≠ 0) hb.ne',he]

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem cond_cost_continuous : ContinuousAt (condCost P A) 0 := by
  have h0 : P.mean (fun y => moment (A y) (G (A y)) 0) = 1 := by simp [moment,Law.mean_const]
  have hd := derivative_mean P (fun y => moment (A y) (G (A y))) _
    (fun y => derivative_moment (A y) _ (Sorted.pos _))
  unfold condCost
  refine extend_zero _ (by simp [h0]) _ ?_
  simpa only [← Law.mean_div,logb] using derivative_log2 _ h0 _ hd

theorem arimoto_derivative :
    HasDerivAt (fun r => logb 2 (P.mean (fun y => V (A y) r)))
      (P.mean (fun y => (A y).mean (fun i => -logb 2 (A y i)))) 0 := by
  have h0 : P.mean (fun y => V (A y) 0) = 1 := by simp [V,psum,Law.total,Law.mean_const]
  have hd := derivative_mean P (fun y => V (A y)) _ (fun y => derivative_V (A y))
  simpa only [← Law.mean_div,logb,neg_div] using derivative_log2 _ h0 _ hd

theorem arimoto_continuous : ContinuousAt (arimoto P A) 0 := by
  unfold arimoto
  exact extend_zero _ (by simp [V,psum,Law.total,Law.mean_const]) _ (arimoto_derivative P A)

end Info.Rank
