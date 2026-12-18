import Information.AggSlope
import Information.Unrestricted
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Real Filter Topology Finset
open scoped Classical
namespace Info.Agg

variable {I : Type} [Fintype I]

def zFinite (P Q : Law I) (r : ℝ) := ∑ i, P.p i ^ r * Q.p i ^ (1-r)

def singular (P Q : Law I) := ∃ i, 0 < P.p i ∧ Q.p i = 0

def zExt (P Q : Law I) (r : ℝ) : EReal :=
  if (1 < r ∧ singular P Q) ∨ (r < 0 ∧ singular Q P) then ⊤ else (zFinite P Q r : ℝ)

def lPrice (P Q : Law I) (s : ℝ) := ∑ i, min (P.p i) (s * Q.p i)

def firstLimit (P Q : Law I) := ∑ i, if 0 < P.p i then Q.p i else 0

theorem z_swap (P Q : Law I) (r : ℝ) : zExt P Q r = zExt Q P (1-r) := by
  have h : 1 < 1-r ↔ r < 0 := by constructor <;> intro <;> linarith
  have k : 1-r < 0 ↔ 1 < r := by constructor <;> intro <;> linarith
  simp only [zExt,h,k,or_comm,zFinite,sub_sub_cancel,mul_comm]

theorem endpoints (P Q : Law I) : zExt P Q 0 = 1 ∧ zExt P Q 1 = 1 := by
  simp [zExt,zFinite,Law.total]

theorem zero_limit (P Q : Law I) :
    Tendsto (zExt P Q) (𝓝[>] 0) (𝓝 (firstLimit P Q : ℝ)) := by
  have he : Tendsto (zFinite P Q) (𝓝[>] 0) (𝓝 (firstLimit P Q)) := by
    apply tendsto_finset_sum
    intro i _
    by_cases hi : 0 < P.p i
    · rw [if_pos hi]
      by_cases hj : 0 < Q.p i
      · have k : ContinuousAt (fun r : ℝ => P.p i ^ r * Q.p i ^ (1-r)) 0 :=
          (continuousAt_const.rpow continuousAt_id (Or.inl hi.ne')).mul
            (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hj.ne'))
        simpa using k.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
      · rw [le_antisymm (le_of_not_gt hj) (Q.nonneg i)]
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with r hr
        rw [zero_rpow (sub_pos.mpr hr).ne',mul_zero]
    · rw [if_neg hi,le_antisymm (le_of_not_gt hi) (P.nonneg i)]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [zero_rpow (show 0 < r from hr).ne',zero_mul]
  apply Tendsto.congr' _ (EReal.tendsto_coe.mpr he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with r hr hr'
  simp [zExt,not_lt_of_ge (show 0 < r from hr).le,not_lt_of_ge (show r < 1 from hr').le]

theorem first_slope (P Q : Law I) :
    derivWithin (lPrice P Q) (Set.Ioi 0) 0 = firstLimit P Q := by
  have he (i : I) : HasDerivWithinAt (fun s : ℝ => min (P.p i) (s*Q.p i))
      (if 0 < P.p i then Q.p i else 0) (Set.Ioi 0) 0 := by
    by_cases h : 0 < P.p i
    · rw [if_pos h]
      have k : HasDerivAt (fun s : ℝ => s * Q.p i) (Q.p i) 0 := by
        simpa using (hasDerivAt_id' (0:ℝ)).mul_const (Q.p i)
      apply k.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (k.continuousAt.tendsto.eventually
          (gt_mem_nhds (show (0:ℝ)*Q.p i < P.p i by simpa)))] with s hs
        exact min_eq_right (le_of_lt hs)
      simp [min_eq_right h.le]
    · rw [if_neg h,le_antisymm (le_of_not_gt h) (P.nonneg i)]
      exact (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr
        (fun s hs => min_eq_left (mul_nonneg (le_of_lt hs) (Q.nonneg i))) (by simp)
  exact (HasDerivWithinAt.sum (u := univ) (fun i _ => he i)).derivWithin (uniqueDiffWithinAt_Ioi _)

theorem zero_event (P Q : Law I) :
    IsGreatest {z : ℝ | ∃ E, P.mass E = 0 ∧ Q.mass E = z} (1 - firstLimit P Q) := by
  let E := univ.filter (fun i => P.p i = 0)
  have e : Q.mass E = 1 - firstLimit P Q := by
    rw [eq_sub_iff_add_eq,Law.mass,← Q.total,firstLimit]
    unfold E
    rw [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      rcases (P.nonneg i).eq_or_lt with h|h
      · simp [h.symm]
      · simp [h.ne',h]
  refine ⟨⟨E,sum_eq_zero fun i hi => (mem_filter.mp hi).2,e⟩,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => Q.nonneg i)
  intro i hi
  have k := single_le_sum (f := P.p) (fun i _ => P.nonneg i) hi
  exact mem_filter.mpr ⟨mem_univ i,le_antisymm (k.trans_eq hA) (P.nonneg i)⟩

theorem unit_gap (P Q : Law I) : min 1 (1:ℝ) - lPrice P Q 1 = TV P Q := by
  rw [min_self,tv_common]
  rfl

end Info.Agg
