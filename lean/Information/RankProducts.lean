import Information.RankRefine

/-! Algebra of independent products on a common state space. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

lemma col_iso (K : Channel X Y) (L : Channel X Z) (e : Y ≃ Z)
    (h : ∀ i y, (K i).p y = (L i).p (e y)) : Equivalent Set.univ K L := by
  constructor
  · refine ⟨fun y => Info.Law.pure (e y),fun i _ z => ?_⟩
    simp [Info.Law.pure,h,mul_ite,Equiv.apply_eq_iff_eq_symm_apply]
  · refine ⟨fun z => Info.Law.pure (e.symm z),fun i _ y => ?_⟩
    simp [Info.Law.pure,h,mul_ite,Equiv.symm_apply_eq]

lemma join_swap (A B : Exp X) : iso (joinE A B) (joinE B A) :=
  col_iso _ _ (Equiv.prodComm A.Y B.Y) (fun _ _ => mul_comm _ _)

lemma join_assoc (A B C : Exp X) : iso (joinE (joinE A B) C) (joinE A (joinE B C)) :=
  col_iso _ _ (Equiv.prodAssoc A.Y B.Y C.Y) (fun _ _ => mul_assoc _ _ _)

lemma join_mono (A : Exp X) {B C : Exp X} (h : dom B C) :
    dom (joinE A B) (joinE A C) :=
  branch_sim A.W B.W C.W (fun _ => h.mono (Set.subset_univ _))

lemma join_mono' (A : Exp X) {B C : Exp X} (h : dom B C) :
    dom (joinE B A) (joinE C A) :=
  (join_swap B A).1.trans ((join_mono A h).trans (join_swap A C).1)

lemma join_iso (A : Exp X) {B C : Exp X} (h : iso B C) :
    iso (joinE A B) (joinE A C) :=
  ⟨join_mono A h.1,join_mono A h.2⟩

lemma join_iso' (A : Exp X) {B C : Exp X} (h : iso B C) :
    iso (joinE B A) (joinE C A) :=
  ⟨join_mono' A h.1,join_mono' A h.2⟩

lemma order_transfer {A D : Exp X} (he : iso A D) (h : cancelsOrder D) : cancelsOrder A :=
  fun B C hc => h B C ((join_iso' B he).2.trans (hc.trans (join_iso' C he).1))

lemma factors_transfer {A D : Exp X} (he : iso A D) (h : allFactors D) : allFactors A := by
  intro T ht
  obtain ⟨B,hB⟩ := h T (ht.trans he.1)
  exact ⟨B,(join_iso' B he).trans hB⟩

lemma inverse_cancels {A Z D : Exp X} (he : iso (joinE A Z) D) (h : cancelsOrder D) :
    cancelsOrder A := by
  intro B C hc
  apply order_transfer ((join_swap Z A).trans he) h B C
  exact (join_assoc Z A B).1.trans ((join_mono Z hc).trans (join_assoc Z A C).2)

lemma division_law {A B C D F G : Exp X} (ho : cancelsOrder A)
    (hb : B ∈ factors A D) (hc : C ∈ factors D F) (hg : G ∈ factors A F) :
    iso G (joinE B C) := by
  apply order_implies_eq A ho G (joinE B C)
  exact Equivalent.trans hg ((Equivalent.symm hc).trans
    ((join_iso' C (Equivalent.symm hb)).trans (join_assoc A B C)))

end Info.Rank
