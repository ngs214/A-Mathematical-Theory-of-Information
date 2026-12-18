import Information.RankRay

/-! P8. Observation refinement is given by a projection f, e.g. first coordinate.
    The prior may have zeros. No reference conditionals on null branches matter. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
variable (p : Info.Law X) (K : Channel X Y) (J : Channel X Z) (f : Z → Y)

def projects := ∀ i y, (K i).p y = ∑ z, if f z = y then (J i).p z else 0

omit [Fintype X] in
lemma projection_le (hf : projects K J f) (i : X) (z : Z) :
    (J i).p z ≤ (K i).p (f z) := by
  rw [hf i]
  have h := single_le_sum (f:=fun u => if f u = f z then (J i).p u else 0)
    (fun u _ => by dsimp; split; exact (J i).nonneg _; exact le_rfl) (mem_univ z)
  simpa using h

omit [Fintype X] in
lemma projection_sum (hf : projects K J f) (i : X) (g : Y → ℝ) :
    ∑ y, (K i).p y * g y = ∑ z, (J i).p z * g (f z) := by
  simp only [hf i,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def condRatio (i : X) (z : Z) :=
  ((J i).p z / (K i).p (f z)) / ((reference p J).p z / (reference p K).p (f z))

def stateInfo (i : X) := ∑ z, (J i).p z * logb 2 (condRatio p K J f i z)
def conditionalI := ∑ i, p.p i * stateInfo p K J f i
def info := ∑ i, p.p i * rowKL p K i

lemma stateInfo_eq (hf : projects K J f) {i : X} (hi : 0 < p.p i) :
    stateInfo p K J f i = rowKL p J i - rowKL p K i := by
  rw [stateInfo,rowKL,rowKL,projection_sum K J f hf i
    (fun y => logb 2 ((K i).p y / (reference p K).p y)),← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : (J i).p z = 0
  · simp [hz]
  have h1 := lt_of_le_of_ne ((J i).nonneg z) (Ne.symm hz)
  have h2 := h1.trans_le (projection_le K J f hf i z)
  have h3 := reference_pos p J hi hz
  have h4 := reference_pos p K hi h2.ne'
  rw [condRatio, logb_div (div_pos h1 h2).ne' (div_pos h3 h4).ne',
    logb_div h1.ne' h2.ne', logb_div h3.ne' h4.ne', logb_div h1.ne' h3.ne', logb_div h2.ne' h4.ne']
  ring

theorem state_slope (hf : projects K J f) {i : X} (hi : 0 < p.p i) :
    HasDerivWithinAt (L p K J i) (stateInfo p K J f i) (Set.Ici 0) 0 := by
  rw [stateInfo_eq p K J f hf hi]
  exact (L_slope p K J hi).hasDerivWithinAt

theorem conditional_slope (hf : projects K J f) :
    conditionalI p K J f =
      ∑ i ∈ univ.filter (fun i => 0 < p.p i), p.p i * derivWithin (L p K J i) (Set.Ici 0) 0 := by
  rw [conditionalI,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i hi
    rw [(state_slope p K J f hf hi).derivWithin (uniqueDiffOn_Ici _ _ Set.left_mem_Ici)]
  · rename_i hi
    rw [le_antisymm (le_of_not_gt hi) (p.nonneg _), zero_mul]

lemma conditional_difference (hf : projects K J f) :
    conditionalI p K J f = info p J - info p K := by
  rw [conditionalI,info,info,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with h|h
  · simp [← h]
  rw [stateInfo_eq p K J f hf h,mul_sub]

variable (R : Channel X T) (g : T → Z)

omit [Fintype X] in
lemma project_chain (hf : projects K J f) (hg : projects J R g) : projects K R (f ∘ g) := by
  intro i y
  simp only [hf i, hg i, ite_sum_zero, Function.comp_apply]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (g t)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem conditional_chain (hf : projects K J f) (hg : projects J R g) :
    conditionalI p K R (f ∘ g) = conditionalI p K J f + conditionalI p J R g := by
  rw [conditional_difference p K R _ (project_chain K J f R g hf hg),
    conditional_difference p K J f hf, conditional_difference p J R g hg]
  ring

end Info.Rank
