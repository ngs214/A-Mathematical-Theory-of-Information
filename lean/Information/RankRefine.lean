import Information.RankUniq
import Information.RankForest

/-! T7(i). A refinement records the old output label together with its answer.
    In a forest we precompute the answers on all branches. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype Y] [Fintype Z] [Fintype T]

def refineExp (A : Exp X) [Nonempty Z] (W : A.Y → Channel X Z) : Exp X :=
  ⟨A.Y × Z, fun i => linked (A.W i) (fun y => W y i)⟩

lemma refine_dom (A : Exp X) [Nonempty Z] (W : A.Y → Channel X Z) :
    dom (refineExp A W) A := by
  refine ⟨fun w => Info.Law.pure w.1,fun i _ y => ?_⟩
  simp only [refineExp,Fintype.sum_prod_type,linked,Info.Law.pure,mul_ite,mul_one,mul_zero,← ite_sum_zero,
    ← mul_sum,Info.Law.total,sum_ite_eq',mem_univ,if_true]

lemma refine_post (A : Exp X) [Nonempty Z] [Nonempty T]
    (W : A.Y → Channel X Z) (V : A.Y → Channel X T)
    (h : ∀ y, Supplies (branch A.W y) (W y) (V y)) :
    dom (refineExp A W) (refineExp A V) := by
  choose D hD using h
  let L : Channel (A.Y × Z) (A.Y × T) :=
    fun z => (Info.Law.pure z.1).prod (D z.1 z.2)
  refine ⟨L, fun i _ w => ?_⟩
  simp only [Fintype.sum_prod_type, L, Info.Law.prod, Info.Law.pure,
    refineExp,linked, ite_mul, one_mul, zero_mul, mul_zero, mul_ite, ite_sum_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  by_cases he : 0 < (A.W i).p w.1
  · rw [hD w.1 i he w.2,mul_sum]
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  · simp [le_antisymm (le_of_not_gt he) ((A.W i).nonneg w.1)]

lemma refine_iso (A B : Exp X) [Nonempty Z] (W : A.Y → Channel X Z)
    (h : ∀ y, Equivalent (branch A.W y) B.W (W y)) :
    iso (joinE A B) (refineExp A W) :=
  ⟨refine_post A (fun _ => B.W) W (fun y => (h y).1),
   refine_post A W (fun _ => B.W) (fun y => (h y).2)⟩

lemma refine_of_dom (A D : Exp X) (h : dom D A) :
    ∃ W : A.Y → Channel X D.Y, iso (refineExp A W) D := by
  obtain ⟨E,hE⟩ := h
  let W : A.Y → Channel X D.Y := fun y i =>
    if hh : 0 < (A.W i).p y then
      ⟨fun z => (D.W i).p z * (E z).p y / (A.W i).p y, fun z =>
         div_nonneg (mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) hh.le,
       by rw [← sum_div,← hE i (Set.mem_univ _),div_self hh.ne']⟩
    else D.W i
  refine ⟨W,linked_right E (refineExp A W).W ?_⟩
  intro i _ y z
  change (A.W i).p y * (W y i).p z = _
  by_cases hh : 0 < (A.W i).p y
  · simp [W,hh,mul_div_cancel₀ _ hh.ne']
  · have hz := single_le_sum (s:=univ) (f:=fun z => (D.W i).p z * (E z).p y)
      (fun z _ => mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) (mem_univ z)
    rw [← hE i (Set.mem_univ _)] at hz
    rw [le_antisymm (le_of_not_gt hh) ((A.W i).nonneg _),zero_mul]
    exact le_antisymm (mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) (hz.trans (le_of_not_gt hh))

lemma forest_compatible [Nonempty Z] (S : Y → Set X) (W : Y → Channel X Z)
    (hf : gForest S) : ∃ B : Exp X, ∀ y, Equivalent (S y) B.W (W y) := by
  choose g hg hg' using hf
  let B : Exp X := ⟨Y → Z, fun i => independently (Y:=fun _ : Y => Z)
    (fun y => W y (g y i))⟩
  refine ⟨B,fun y => ⟨?_,?_⟩⟩
  · refine ⟨read (fun _ => Z) y,fun i hi z => ?_⟩
    rw [table_marginal,marginal,hg y i hi]
  · by_cases hy : (S y).Nonempty
    · obtain ⟨x,hx⟩ := hy
      let L : Channel Z (Y → Z) := fun z => independently (Y:=fun _ : Y => Z)
        (fun u => if u = y then Info.Law.pure z else W u (g u x))
      refine ⟨L,fun i hi t => ?_⟩
      simp only [B,L,independently]
      rw [← mul_prod_erase _ _ (mem_univ y),hg y i hi]
      have h (z : Z) : (∏ u, ((if u = y then Info.Law.pure z else W u (g u x))).p (t u)) =
          (if z = t y then 1 else 0) * ∏ u ∈ univ.erase y, (W u (g u i)).p (t u) := by
        rw [← mul_prod_erase _ _ (mem_univ y),if_pos rfl]
        refine congrArg ((Info.Law.pure z).p (t y) * ·) (prod_congr rfl fun u hu => ?_)
        have hn := (mem_erase.mp hu).1
        rw [if_neg hn,hg' u y hn x hx i hi]
      simp [h,mul_ite,ite_mul]
    · exact ⟨fun _ => Info.Law.pure (Classical.arbitrary _),fun i hi => (hy ⟨i,hi⟩).elim⟩

theorem forest_factors (A : Exp X) (hf : gForest (branch A.W)) : allFactors A := by
  intro D hd
  obtain ⟨W,hW⟩ := refine_of_dom A D hd
  obtain ⟨B,hB⟩ := forest_compatible _ W hf
  exact ⟨B,Equivalent.trans (refine_iso A B W hB) hW⟩

end Info.Rank
