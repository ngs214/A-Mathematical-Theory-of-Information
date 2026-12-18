import Information.AggSymmetry
import Information.RankNoisy

/-! Two states, one-state tests, and the relation to the two-cost score. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Obs
open scoped Classical Topology
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma one_state (K : Channel X Y) (i : X) : hell K (Info.Law.pure i).p = 1 := by
  apply Eq.trans _ (K i).total
  refine sum_congr rfl fun y _ => ?_
  rw [prod_eq_single i]
  · simp [Info.Law.pure]
  · intro j _ h
    simp [Info.Law.pure,h.symm]
  · simp

lemma one_state_gate (K : Channel X Y) (i : X) :
    transform (Info.Law.pure i) {i} K = 1 := by
  have h : pos (Info.Law.pure i) = {i} := by
    ext x
    by_cases e : i = x <;> simp [pos,Info.Law.pure,e,Ne.symm,eq_comm]
  rw [← h,on_support,one_state]

variable (P Q : Info.Law Y)
def pairRows : Channel Bool Y := fun b => if b then P else Q
def pairWeight (p : ℝ) : Bool → ℝ := fun b => if b then p else 1-p

lemma binary_overlap (p : ℝ) :
    hell (pairRows P Q) (pairWeight p) = ∑ y, (P.p y)^p * (Q.p y)^(1-p) := by
  simp [hell,pairRows,pairWeight,Fintype.prod_bool]

lemma binary_swap (p : ℝ) :
    hell (pairRows P Q) (pairWeight p) = hell (pairRows Q P) (pairWeight (1-p)) := by
  rw [binary_overlap,binary_overlap]
  simp [mul_comm]

lemma two_costs (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let I := {y // 0 < P.p y ∧ 0 < Q.p y}
    hell (pairRows P Q) (pairWeight p) = Agg.Z p ((univ : Finset I).toList.map
      (fun y => ((⟨P.p y.val,y.property.1⟩,⟨Q.p y.val,y.property.2⟩) : Agg.Pair))) := by
  dsimp
  rw [binary_overlap,Agg.Z,List.map_map]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => 0 < P.p y ∧ 0 < Q.p y)
    (fun y => (P.p y)^p * (Q.p y)^(1-p))]
  rw [sum_eq_zero (s:=univ) (f:=fun y : {y // ¬(0 < P.p y ∧ 0 < Q.p y)} =>
      (P.p y.val)^p * (Q.p y.val)^(1-p)),add_zero]
  · rw [Finset.sum_map_toList]
    rfl
  · intro y _
    by_cases he : 0 < P.p y.val
    · have h := le_antisymm (le_of_not_gt (fun h => y.property ⟨he,h⟩)) (Q.nonneg y.val)
      rw [h,zero_rpow (sub_pos.mpr hp').ne',mul_zero]
    · rw [le_antisymm (le_of_not_gt he) (P.nonneg y.val),zero_rpow hp.ne',zero_mul]

lemma binary_zero : hell (pairRows P Q) (pairWeight 0) = 1 := by
  rw [binary_overlap]
  simp [Q.total]

lemma binary_limit :
    Tendsto (fun p => hell (pairRows P Q) (pairWeight p)) (𝓝[>] (0:ℝ))
      (𝓝 (∑ y, if 0 < P.p y then Q.p y else 0)) := by
  simp only [binary_overlap]
  apply tendsto_finset_sum
  intro y _
  rcases (P.nonneg y).eq_or_lt with e|e
  · simp only [← e,lt_self_iff_false,if_false]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [zero_rpow (show 0 < p from hp).ne',zero_mul]
  rw [if_pos e]
  rcases (Q.nonneg y).eq_or_lt with h|h
  · simp only [← h]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with p hp
    rw [zero_rpow (sub_pos.mpr (show p < 1 from hp)).ne',mul_zero]
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using (tendsto_const_nhds.rpow hi (Or.inl e.ne')).mul
      (tendsto_const_nhds.rpow ((tendsto_const_nhds (x:=(1:ℝ))).sub hi) (Or.inl h.ne'))

lemma binary_all_gate :
    transform (Info.Law.pure false) Set.univ (pairRows P Q) =
    ∑ y, if 0 < P.p y then Q.p y else 0 := by
  refine sum_congr rfl fun y _ => ?_
  rcases (Q.nonneg y).eq_or_lt with h|h
  · simp [gated,pairRows,Info.Law.pure,Fintype.prod_bool,← h]
  simp [gated,pairRows,Info.Law.pure,Fintype.prod_bool,h]

lemma binary_jump :
    hell (pairRows P Q) (pairWeight 0) - transform (Info.Law.pure false) Set.univ
      (pairRows P Q) = ∑ y, if P.p y = 0 then Q.p y else 0 := by
  rw [binary_zero,binary_all_gate,sub_eq_iff_eq_add,← sum_add_distrib]
  apply Eq.trans Q.total.symm
  refine sum_congr rfl fun y _ => ?_
  rcases (P.nonneg y).eq_or_lt with h|h
  · simp [← h]
  simp [h,h.ne']

end Info.Rank
