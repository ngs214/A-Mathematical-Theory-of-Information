import Information.ScaleSpectrumRates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Derivative at the removable singularity of Sibson information.
    The joint continuity proof includes disappearing output columns. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
variable {X : Type} [Fintype X]
instance lawTop : TopologicalSpace (Law X) := TopologicalSpace.induced Law.p inferInstance

theorem p_cont (x : X) : Continuous (fun p : Law X => p.p x) :=
  (continuous_apply x).comp (continuous_induced_dom (f:=fun p : Law X => p.p))

instance lawCompact : CompactSpace (Law X) := by
  constructor
  have hi : IsInducing (fun p : Law X => p.p) := ⟨rfl⟩
  rw [hi.isCompact_iff]
  have he : (fun p : Law X => p.p) '' Set.univ =
      Set.Icc (0 : X → ℝ) 1 ∩ {v | ∑ i, v i = 1} := by
    ext v
    constructor
    · rintro ⟨p,_,rfl⟩
      exact ⟨⟨p.nonneg,fun i => (single_le_sum (f:=p.p) (fun j _ => p.nonneg j)
        (mem_univ i)).trans_eq p.total⟩,p.total⟩
    · intro h
      exact ⟨⟨v,h.1.1,h.2⟩,Set.mem_univ _,rfl⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)

variable (A : Chan) (P : Law A.X) (y : A.Y) {p : ℝ}
def base (p : ℝ) := ∑ x, P.p x * (A.W x).p y ^ p
def slope (p : ℝ) := ∑ x, P.p x * (A.W x).p y ^ p * log ((A.W x).p y)
def root (p : ℝ) := base A P y p ^ (1/p)
def Droot (p : ℝ) :=
  (root A P y p * (slope A P y p / base A P y p) - root A P y p * log (root A P y p)) / p
def Dbits (A : Chan) (P : Law A.X) (p : ℝ) :=
  ((∑ y, Droot A P y p) / Psi A P p) / log 2

theorem base_nn (p : ℝ) : 0 ≤ base A P y p :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (rpow_nonneg (Law.nonneg _ _) _)

theorem term_deriv {a : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => a^t) (a^p * log a) p := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_rpow hp.ne',zero_mul]
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with q hq
    exact zero_rpow (ne_of_gt hq)
  · simpa using (hasDerivAt_const p a).rpow (hasDerivAt_id p) h

theorem base_deriv (hp : 0 < p) : HasDerivAt (base A P y) (slope A P y p) p := by
  apply HasDerivAt.sum (A:=fun x t => P.p x * (A.W x).p y ^ t)
  intro i _
  rw [mul_assoc]
  exact (term_deriv ((A.W i).nonneg y) hp).const_mul _

theorem base_null (hp : 0 < p) (h : base A P y p = 0) {q : ℝ} (hq : 0 < q) :
    base A P y q = 0 := by
  apply sum_eq_zero
  intro x hx
  rcases (P.nonneg x).eq_or_lt with hx|hx
  · rw [← hx, zero_mul]
  rcases ((A.W x).nonneg y).eq_or_lt with hw|hw
  · rw [← hw,zero_rpow hq.ne',mul_zero]
  have hpos : 0 < base A P y p :=
    sum_pos' (fun i _ => mul_nonneg (P.nonneg _) (rpow_nonneg (Law.nonneg _ _) _))
      ⟨x,mem_univ _,mul_pos hx (rpow_pos_of_pos hw _)⟩
  exact (hpos.ne' h).elim

theorem root_deriv (hp : 0 < p) : HasDerivAt (root A P y) (Droot A P y p) p := by
  rcases (base_nn A P y p).eq_or_lt with h|h
  · have hr : root A P y p = 0 := by rw [root,← h,zero_rpow (one_div_pos.mpr hp).ne']
    simp only [Droot,hr,zero_mul,sub_zero,zero_div]
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with q hq
    rw [root,base_null A P y hp h.symm hq,zero_rpow (one_div_pos.mpr hq).ne']
  · have hd : HasDerivAt (fun t : ℝ => 1/t) (-(1/p^2)) p := by
      simpa [neg_div] using (hasDerivAt_const p (1:ℝ)).div (hasDerivAt_id p) hp.ne'
    convert (base_deriv A P y hp).rpow hd h using 1
    unfold Droot root
    rw [Real.log_rpow h,Real.rpow_sub_one h.ne']
    ring

theorem psi_pos (hp : 0 < p) : 0 < Psi A P p := by
  obtain ⟨x,hx⟩ := positive P
  obtain ⟨z,hz⟩ := positive (A.W x)
  refine sum_pos' (fun i _ => rpow_nonneg (base_nn A P i p) _) ⟨z,mem_univ _,?_⟩
  apply rpow_pos_of_pos
  exact sum_pos' (fun i _ => mul_nonneg (P.nonneg _) (rpow_nonneg (Law.nonneg _ _) _))
    ⟨x,mem_univ _,mul_pos hx (rpow_pos_of_pos hz _)⟩

theorem bits_deriv (hp : 0 < p) :
    HasDerivAt (fun q => bits (Psi A P q)) (Dbits A P p) p := by
  have h : HasDerivAt (Psi A P) (∑ y, Droot A P y p) p :=
    HasDerivAt.sum (A:=fun y => root A P y) fun y _ => root_deriv A P y hp
  exact (h.log (psi_pos A P hp).ne').div_const _

theorem psi_one : Psi A P 1 = 1 := by
  simpa [Psi,out] using out_total A P

theorem derivative_one : Dbits A P 1 = mutualInfo A P := by
  have he (y : A.Y) : Droot A P y 1 = slope A P y 1 - out A P y * log (out A P y) := by
    have hb : base A P y 1 = out A P y := by simp [base,out]
    simp only [Droot,root,hb,div_one,rpow_one]
    rcases (out_nn A P y).eq_or_lt with h|h
    · have hs : slope A P y 1 = 0 := by
        apply sum_eq_zero
        intro x _
        rw [rpow_one]
        have hz := single_le_sum (f:=fun i => P.p i * (A.W i).p y)
          (fun i _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _)) (mem_univ x)
        rw [(mul_nonneg (P.nonneg x) ((A.W x).nonneg y)).antisymm (hz.trans_eq h.symm) |>.symm,
          zero_mul]
      simp [hs]
    · rw [mul_div_cancel₀ _ h.ne']
  rw [Dbits,psi_one,div_one,mutualInfo,sum_comm,sum_div]
  apply sum_congr rfl
  intro z _
  rw [he,slope,out, sum_mul,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [rpow_one]
  rcases (P.nonneg i).eq_or_lt with h|h
  · simp [← h]
  rcases ((A.W i).nonneg z).eq_or_lt with hw|hw
  · simp [← hw]
  have ho : 0 < out A P z := sum_pos' (fun j _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _))
    ⟨i,mem_univ _,mul_pos h hw⟩
  unfold out at ho
  rw [bits,Real.logb,Real.log_div hw.ne' ho.ne']
  ring
end Info.Scale
