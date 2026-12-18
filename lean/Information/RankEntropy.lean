import Information.RankODE

/-! The order-one profile has second derivative -1/(ln 2 x(1-x)),
    ruling out agreement with any polynomial on an open interval. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Polynomial
open scoped Classical Topology ContDiff

def binaryH (x : ℝ) := -x * logb 2 x - (1-x) * logb 2 (1-x)

lemma binaryH_smooth : ContDiffOn ℝ ∞ binaryH (Set.Ioo 0 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ℝ => 1-x) (Set.Ioo 0 1) :=
    contDiffOn_const.sub contDiffOn_id
  have h2 : ContDiffOn ℝ ∞ log (Set.Ioo 0 1) :=
    contDiffOn_id.log (fun _ hx => hx.1.ne')
  have h3 : ContDiffOn ℝ ∞ (fun x : ℝ => log (1-x)) (Set.Ioo 0 1) :=
    h1.log (fun _ hx => (sub_pos.mpr hx.2).ne')
  exact (contDiffOn_id.neg.mul (h2.div_const _)).sub (h1.mul (h3.div_const _))

lemma binaryH_slope {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt binaryH ((log (1-x) - log x) / log 2) x := by
  have h := hasDerivAt_id' x
  have h0 := hx.1
  have h1 := sub_pos.mpr hx.2
  have h2 := h.const_sub 1
  have hh := (h.neg.mul ((h.log h0.ne').div_const (log 2))).sub
    (h2.mul ((h2.log h1.ne').div_const (log 2)))
  unfold binaryH logb
  convert hh using 1
  have h3 : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

lemma binaryH_ode {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (P : ℝ[X])
    (he : binaryH =ᶠ[𝓝 x] pe P) :
    pe (Polynomial.C (log 2) * Lder P) x = pe (Polynomial.C (-1)) x := by
  have h1 : (fun t => (log (1-t) - log t) / log 2) =ᶠ[𝓝 x] pe P.derivative := by
    filter_upwards [he.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hx] with t ht ht'
    exact (binaryH_slope ht').unique ((pe_deriv P t).congr_of_eventuallyEq ht)
  have hu := hx.1
  have hv := sub_pos.mpr hx.2
  have h := hasDerivAt_id' x
  have hr := ((((h.const_sub 1).log hv.ne').sub (h.log hu.ne')).div_const (log 2)).unique
    ((pe_deriv P.derivative x).congr_of_eventuallyEq h1)
  have h3 : 0 < log 2 := log_pos (by norm_num)
  field_simp at hr
  simp only [pe,Lder,eval_mul,eval_C,eval_sub,eval_X] at hr ⊢
  linarith

theorem binaryH_nonpoly : SmoothNP binaryH := by
  refine ⟨binaryH_smooth,fun x hx P he => ?_⟩
  have h : Polynomial.C (log 2) * Lder P = Polynomial.C (-1) := by
    apply poly_eq_local (x:=x)
    filter_upwards [he.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hx] with t ht ht'
    exact binaryH_ode ht' P ht
  have hh := congrArg (fun Q => pe Q 0) h
  simp [pe,Lder] at hh

end Info.Rank
