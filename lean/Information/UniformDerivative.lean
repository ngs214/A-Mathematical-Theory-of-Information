import Information.ScaleContinuous
noncomputable section
open Filter Topology Finset Real
namespace Info.Scale
variable (A : Chan)
def slopeCap := peak (slopeBound A)
theorem slope_cap_nn : 0 ≤ slopeCap A :=
  (abs_nonneg _).trans ((le_peak (fun x => |log ((A.W x).p (Classical.arbitrary A.Y))|)
    (Classical.arbitrary _)).trans (le_peak (slopeBound A) _))
theorem slope_bound (P : Law A.X) (y : A.Y) {p : ℝ} (hp : 0 < p) :
    |slope A P y p| ≤ slopeCap A * base A P y p := by
  rcases (base_nn A P y p).eq_or_lt with h|h
  · have he := (base_deriv A P y hp).deriv
    have hz : base A P y =ᶠ[𝓝 p] fun _ => 0 :=
      (eventually_gt_nhds hp).mono fun _ hq => base_null A P y hp h.symm hq
    rw [← he,hz.deriv_eq,deriv_const,abs_zero,← h,mul_zero]
  have he := (ratio_bound A P y p).trans (le_peak (slopeBound A) y)
  rwa [abs_div,abs_of_pos h,div_le_iff₀ h] at he

theorem root_bound (P : Law A.X) (y : A.Y) {p : ℝ} (hp : 1/2 ≤ p) :
    |Droot A P y p| ≤ 2*(slopeCap A+2)*root A P y p*(1+|log (base A P y p)|) := by
  rcases (base_nn A P y p).eq_or_lt with h|h
  · have hr : root A P y p = 0 := by
      rw [root,← h,zero_rpow (one_div_pos.mpr (by linarith : 0<p)).ne']
    simp [Droot,hr]
  have ht : 0 < p := by linarith
  have hr : 0 ≤ root A P y p := rpow_nonneg h.le _
  have hd := (ratio_bound A P y p).trans (le_peak (slopeBound A) y)
  have hj : |log (root A P y p)| ≤ 2*|log (base A P y p)| := by
    rw [root,log_rpow h,abs_mul,abs_of_pos (one_div_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr (by linarith)) (abs_nonneg _)
  rw [Droot,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr]
  have hj' := add_le_add (mul_le_mul_of_nonneg_left hd hr) (mul_le_mul_of_nonneg_left hj hr)
  apply hj'.trans
  have hu := slope_cap_nn A
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity))
  unfold slopeCap at hu ⊢
  linarith [mul_nonneg hr hu,mul_nonneg (mul_nonneg hr hu) (abs_nonneg (log (base A P y p))),hr]

theorem uniform_derivative :
    TendstoUniformly (fun p (P : Law A.X) => (bits (Psi A P p)-bits (Psi A P 1))/(p-1))
      (mutualInfo A) (𝓝[≠] (1:ℝ)) := by
  let f (x : Set.Ioi (0:ℝ)) (P : Law A.X) := dist (mutualInfo A P) (Ip A P x.val / x.val)
  have hc : Continuous ↿f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hp := (continuous_subtype_val.comp continuous_fst).tendsto x
    have he := tend_Ip A x.2 (continuous_snd.tendsto x) hp x.1.property
    have hm : Continuous (mutualInfo A) := by simpa [Ip] using Ip_cont A zero_lt_one
    exact ((hm.comp continuous_snd).tendsto x).dist (he.div hp (ne_of_gt x.1.property))
  have hg := (isCompact_univ (X:=Law A.X)).continuous_sSup (f:=f) hc
  let o : Set.Ioi (0:ℝ) := ⟨1,show (0:ℝ)<1 by norm_num⟩
  have hl : Tendsto (fun x => sSup (f x '' Set.univ)) (𝓝 o) (𝓝 0) := by
    simpa [f,o,Ip,Set.image_univ] using hg.tendsto o
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let g := fun p : ℝ => if h : 0 < p then (⟨p,h⟩ : Set.Ioi (0:ℝ)) else o
  have ha : Tendsto g (𝓝 1) (𝓝 o) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_id.congr'
    filter_upwards [lt_mem_nhds zero_lt_one] with x hx using by simp [g,hx]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds ((hl.comp ha).eventually (gt_mem_nhds hε))] with p hp hpos hh
  intro P
  have hu : f (g p) P < ε := lt_of_le_of_lt
    (le_csSup ((isCompact_univ.image (hc.comp (continuous_const.prodMk continuous_id :
      Continuous (fun P : Law A.X => (g p,P))))).bddAbove) (Set.mem_image_of_mem _ (Set.mem_univ P))) hh
  have hn : p ≠ 1 := hp
  change 0 < p at hpos
  simp only [f,g,dif_pos hpos,Ip,if_neg hn] at hu
  rw [psi_one,show bits 1 = 0 by simp [bits,logb],sub_zero]
  convert hu using 2
  field_simp [sub_ne_zero.mpr hn]
  ring
end Info.Scale
