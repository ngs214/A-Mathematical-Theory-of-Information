import Information.RankBinary
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A smooth function that is nowhere locally polynomial stays so after
    differentiation. This avoids an analytic continuation assumption in T5. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Polynomial
open scoped Classical Topology ContDiff

def pe (P : ℝ[X]) : ℝ → ℝ := fun x => P.eval x

lemma pe_deriv (P : ℝ[X]) (x : ℝ) : HasDerivAt (pe P) (pe P.derivative x) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    unfold pe
    simpa [pe, derivative_add, eval_add, Pi.add_def] using hP.add hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow]
    unfold pe
    simpa [pe, eval_mul, eval_C, eval_pow, eval_X, mul_assoc] using (hasDerivAt_pow n x).const_mul a

lemma poly_primitive (P : ℝ[X]) : ∃ Q : ℝ[X], Q.derivative = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨P',rfl⟩ := hP
    obtain ⟨Q',rfl⟩ := hQ
    exact ⟨P'+Q',derivative_add⟩
  | monomial n a =>
    refine ⟨Polynomial.C (a / ((n:ℝ)+1)) * X^(n+1), ?_⟩
    rw [derivative_C_mul_X_pow, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity),
      Nat.add_sub_cancel, C_mul_X_pow_eq_monomial]

def SmoothNP (f : ℝ → ℝ) := ContDiffOn ℝ ∞ f (Set.Ioo 0 1) ∧
  ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ P : ℝ[X], ¬ f =ᶠ[𝓝 x] pe P

lemma SmoothNP.diff {f : ℝ → ℝ} (h : SmoothNP f) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ f x :=
  (h.1.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)

lemma SmoothNP.derived {f : ℝ → ℝ} (h : SmoothNP f) : SmoothNP (deriv f) := by
  refine ⟨h.1.deriv_of_isOpen isOpen_Ioo (by simp), fun x hx P he => ?_⟩
  obtain ⟨Q,rfl⟩ := poly_primitive P
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) he)
  have h1 : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun t ht => (h.diff t (hab ht).1).differentiableWithinAt
  have h2 : DifferentiableOn ℝ (pe Q) (Set.Ioo a b) :=
    fun t _ => (pe_deriv Q t).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo h1 h2
    (fun t ht => ((hab ht).2 : deriv f t = pe Q.derivative t).trans (pe_deriv Q t).deriv.symm)
  apply h.2 x hx (Q + Polynomial.C c)
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo a b from ⟨ha,hb⟩)] with t ht
  simpa [pe] using hc ht

lemma poly_eq_local {P Q : ℝ[X]} {x : ℝ} (he : pe P =ᶠ[𝓝 x] pe Q) : P = Q := by
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  exact eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (ha.trans hb)).mono hab)

end Info.Rank
