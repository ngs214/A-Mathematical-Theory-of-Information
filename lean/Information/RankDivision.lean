import Information.RankCancel

/-! C5. Classes are represented by their principal downsets.
    Inclusion is exactly the comparison order. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type}

def down (A : Exp X) := {B | dom A B}
abbrev EClass (X : Type) := ↥(Set.range (down (X:=X)))
def cls (A : Exp X) : EClass X := ⟨down A,Set.mem_range_self A⟩
def rep (c : EClass X) := c.property.choose
lemma cls_rep (c : EClass X) : cls (rep c) = c := Subtype.ext c.property.choose_spec

lemma cls_le (A B : Exp X) : cls A ≤ cls B ↔ dom B A :=
  ⟨fun h => h (show A ∈ down A from Supplies.refl _ _),fun h _ hc => h.trans hc⟩

lemma cls_eq (A B : Exp X) : cls A = cls B ↔ iso A B := by
  rw [le_antisymm_iff,cls_le,cls_le]
  exact and_comm

def multClass (A : Exp X) (c : EClass X) : Set.Ici (cls A) :=
  ⟨cls (joinE A (rep c)),(cls_le _ _).mpr (forget_right _ _)⟩

lemma mult_correct (A B : Exp X) : (multClass A (cls B)).val = cls (joinE A B) :=
  (cls_eq _ _).mpr (join_iso A ((cls_eq _ _).mp (cls_rep (cls B))))

lemma mult_le {A : Exp X} (ho : cancelsOrder A) (c d : EClass X) :
    multClass A c ≤ multClass A d ↔ c ≤ d := by
  change cls (joinE A (rep c)) ≤ cls (joinE A (rep d)) ↔ _
  rw [cls_le,show c ≤ d ↔ cls (rep c) ≤ cls (rep d) by rw [cls_rep,cls_rep],cls_le]
  exact ⟨ho _ _,join_mono A⟩

variable [Fintype X] [Nontrivial X] {A : Exp X}

lemma has_factor (ho : cancelsOrder A) : allFactors A :=
  ((singleton_iff A).mp ((unique_factorization A).1.mpr ho)).1

lemma mult_bijective (ho : cancelsOrder A) : Function.Bijective (multClass A) := by
  constructor
  · intro c d h
    exact le_antisymm ((mult_le ho c d).mp h.le) ((mult_le ho d c).mp h.ge)
  · intro d
    have hh := (cls_le A (rep d.val)).mp (by rw [cls_rep]; exact d.property)
    obtain ⟨B,hB⟩ := has_factor ho _ hh
    exact ⟨cls B,Subtype.ext ((mult_correct A B).trans (((cls_eq _ _).mpr hB).trans
      (cls_rep d.val)))⟩

def multiplication (ho : cancelsOrder A) : EClass X ≃o Set.Ici (cls A) where
  toEquiv := Equiv.ofBijective (multClass A) (mult_bijective ho)
  map_rel_iff' := mult_le ho _ _

lemma multiplication_formula (ho : cancelsOrder A) (B : Exp X) :
    (multiplication ho (cls B)).val = cls (joinE A B) := mult_correct A B

lemma inverse_class (ho : cancelsOrder A) (D : Exp X) (hd : dom D A) (B : Exp X) :
    (multiplication ho).symm ⟨cls D,(cls_le _ _).mpr hd⟩ = cls B ↔ B ∈ factors A D := by
  rw [OrderIso.symm_apply_eq,eq_comm,Subtype.ext_iff,multiplication_formula,cls_eq]
  rfl

omit [Nontrivial X] in
lemma order_eval [Nonempty X] (B C : Exp X) :
    (∀ t, Bayes.eval C t ≤ Bayes.eval B t) ↔ dom B C := by
  constructor
  · intro h
    apply (comparison B.W C.W).2.2.2.mp
    intro U _ _ D
    exact h ⟨U,D.matrix,D.nonneg,D.norm⟩
  · intro h t
    exact (payoff_value C t.F).ge.trans ((payoff_mono h t.F).trans_eq (payoff_value B t.F))

lemma supplements_formula (ho : cancelsOrder A) {D Q : Exp X} (hq : Q ∈ factors A D) :
    Bayes.supplements A D = {B | dom B Q} := by
  ext B
  constructor
  · intro h
    apply ho B Q
    apply Supplies.trans _ (Equivalent.symm hq).1
    apply (order_eval _ _).mp
    intro t
    exact (sub_le_sub_iff_right _).mp (h t)
  · intro h t
    exact sub_le_sub ((order_eval _ _).mpr ((join_mono A h).trans (Equivalent.trans
      hq (Equivalent.refl _ _)).1) t) le_rfl

omit [Nontrivial X] in
lemma radius_vanish [Nonempty X] {D Q : Exp X} (hq : Q ∈ factors A D) : Bayes.radius A D = 0 := by
  have hn (B C : Exp X) : 0 ≤ Bayes.err B C := by
    obtain ⟨E,_,hE⟩ := (game B.W C.W).1.1
    exact (worst_nonneg 1 C.W E).trans_eq hE.symm
  have hz (B C : Exp X) (h : dom B C) : Bayes.err B C ≤ 0 := by
    obtain ⟨t,ht⟩ := (Bayes.exact_gain B C).1
    exact ht.ge.trans (sub_nonpos.mpr ((order_eval B C).mpr h t))
  rw [Bayes.radius,Profile.radius_eq _ Bayes.exact_gain]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨Q,le_antisymm (max_le (hz _ _ (show iso (joinE A Q) D from hq).1)
      (hz _ _ (show iso (joinE A Q) D from hq).2)) ((hn _ _).trans (le_max_left _ _))⟩
  · rintro _ ⟨B,rfl⟩
    exact (hn _ _).trans (le_max_left _ _)

theorem division (ho : cancelsOrder A) (D : Exp X) (hd : dom D A) :
    (factors A D).Nonempty ∧
    (∀ Q ∈ factors A D, Bayes.supplements A D = {B | dom B Q}) ∧ Bayes.radius A D = 0 := by
  obtain ⟨Q,hQ⟩ := has_factor ho D hd
  exact ⟨⟨Q,hQ⟩,fun _ h => supplements_formula ho h,radius_vanish hQ⟩

end Info.Rank
