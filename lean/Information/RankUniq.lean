import Information.RankParity
import Information.TablesPaste
import Information.Profiles

/-! T7(ii). Quantification over experiments includes their finite output
    alphabets. A representative is unique up to mutual simulation. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

lemma law_live (p : Info.Law Y) : ∃ y, 0 < p.p y := by
  by_contra! hn
  have := sum_nonpos (s := univ) fun y _ => hn y
  rw [p.total] at this
  linarith

lemma preserves_positive {K : Channel X Y} {C : Channel X Z}
    (h : Supplies Set.univ K C) (hk : positiveColumn K) : positiveColumn C := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨y,hy⟩ := hk
  obtain ⟨z,hz⟩ := law_live (D y)
  refine ⟨z,fun i => ?_⟩
  rw [hD i (Set.mem_univ _)]
  exact (mul_pos (hy i) hz).trans_le (single_le_sum
    (f:=fun v => (K i).p v * (D v).p z)
    (fun v _ => mul_nonneg ((K i).nonneg _) ((D v).nonneg _)) (mem_univ y))

abbrev dom (A B : Exp X) := Supplies Set.univ A.W B.W
abbrev iso (A B : Exp X) := Equivalent Set.univ A.W B.W
abbrev joinE (A B : Exp X) := Bayes.prod A B

def cancelsEq (A : Exp X) := ∀ B C, iso (joinE A B) (joinE A C) → iso B C
def cancelsOrder (A : Exp X) := ∀ B C, dom (joinE A B) (joinE A C) → dom B C

def factors (A D : Exp X) := {B | iso (joinE A B) D}
def uniqueFactors (A : Exp X) := ∀ D, dom D A →
  ∀ B ∈ factors A D, ∀ C ∈ factors A D, iso B C
def allFactors (A : Exp X) := ∀ D, dom D A → (factors A D).Nonempty
def uniqueExist (A : Exp X) := ∀ D, dom D A →
  ∃ B ∈ factors A D, ∀ C ∈ factors A D, iso B C

lemma forget_right (A B : Exp X) : dom (joinE A B) A := by
  refine ⟨fun w => Info.Law.pure w.1,fun i _ y => ?_⟩
  simp only [Fintype.sum_prod_type,joinE,Bayes.prod,Info.Law.prod,Info.Law.pure,mul_ite,
    mul_one,mul_zero]
  rw [sum_comm]
  simp [← mul_sum,Info.Law.total]

lemma unique_iff (A : Exp X) : uniqueFactors A ↔ cancelsEq A := by
  constructor
  · intro h B C he
    exact h _ (forget_right A C) _ he _ (Equivalent.refl _ _)
  · intro h D _ B hB C hC
    exact h B C (Equivalent.trans hB (Equivalent.symm hC))

lemma singleton_iff (A : Exp X) : uniqueExist A ↔ allFactors A ∧ uniqueFactors A := by
  constructor
  · intro h
    refine ⟨fun D hD => ?_,fun D hD B hB C hC => ?_⟩
    · obtain ⟨B,hB,_⟩ := h D hD
      exact ⟨B,hB⟩
    · obtain ⟨T,_,hT⟩ := h D hD
      exact (Equivalent.symm (hT B hB)).trans (hT C hC)
  · rintro ⟨he,hu⟩ D hD
    obtain ⟨B,hB⟩ := he D hD
    exact ⟨B,hB,hu D hD B hB⟩

lemma order_implies_eq (A : Exp X) (ho : cancelsOrder A) : cancelsEq A :=
  fun B C h => ⟨ho B C h.1,ho C B h.2⟩

variable [Fintype X] [Nontrivial X]
def parityExp (s : Bool) : Exp X := ⟨Bits X,parity s⟩

theorem cancels_iff (A : Exp X) : cancelsEq A ↔ positiveColumn A.W := by
  constructor
  · intro h
    by_contra hn
    have he : iso (joinE A (parityExp true)) (joinE A (parityExp false)) := by
      apply (branch_cancellation A.W (parity true) (parity false)).mpr
      intro y
      obtain ⟨j,hj⟩ := not_forall.mp (fun h => hn ⟨y,h⟩)
      exact ⟨parity_local true _ j hj,parity_local false _ j hj⟩
    exact parity_neg (X:=X) (preserves_positive (h _ _ he).1 parity_pos)
  · intro h B C
    exact cancel_pos A.W B.W C.W h

theorem uniqueness (A : Exp X) : uniqueFactors A ↔ positiveColumn A.W :=
  (unique_iff A).trans (cancels_iff A)

end Info.Rank
