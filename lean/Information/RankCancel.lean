import Information.RankAppend

/-! T7(iii). Every failure of the disclosure form among equivalence-
    cancellative experiments has a strict witness on incomparable factors. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X] [Nontrivial X] {A : Exp X}

theorem split_failure (hp : positiveColumn A.W) (hn : ¬isJ A) :
    ∃ B C, dom (joinE A B) (joinE A C) ∧ ¬dom B C := by
  have hm := merged_iso A
  have hn' : ¬isJ (merged A) := by
    rintro ⟨a,ha,he⟩
    exact hn ⟨a,ha,hm.symm.trans he⟩
  obtain ⟨L⟩ := exchange_data (merged_reduced A) (preserves_positive hm.2 hp) hn'
  obtain ⟨u,hu,hui,ht⟩ := L.separates (merged_reduced A)
  obtain ⟨ε,hε,hε',hw⟩ := L.small_split u ht
  let B := L.exchangeExp true ε hε.le hε'.le
  let C := L.exchangeExp false ε hε.le hε'.le
  refine ⟨B,C,(join_iso' B hm).2.trans ((L.product_compare ε hε.le hε'.le).trans
    (join_iso' C hm).1),fun hc => ?_⟩
  have he := sub_nonpos.mpr (payoff_mono hc (absTest u))
  unfold B C at he
  rw [L.isolated_gap ε hε.le hε'.le u hu hw] at he
  exact (mul_pos L.gamma_pos (mul_pos (mul_pos hε L.pi) (abs_pos.mpr hui))).not_le he

theorem order_iff_J (A : Exp X) : cancelsOrder A ↔ isJ A := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨B,C,hc,hnc⟩ := split_failure ((cancels_iff A).mp (order_implies_eq A h)) hn
    exact hnc (h B C hc)
  · exact fun hj => inverse_order (J_inverse hj)

theorem unique_factorization (A : Exp X) :
    (uniqueExist A ↔ cancelsOrder A) ∧ (cancelsOrder A ↔ isJ A) ∧
      (cancelsOrder A ↔ hasInverse A) :=
  ⟨⟨fun h => (order_iff_J A).mpr (singleton_J h),
    fun h => J_singleton ((order_iff_J A).mp h)⟩,order_iff_J A,
    ⟨fun h => J_inverse ((order_iff_J A).mp h),inverse_order⟩⟩

theorem strict_comparison (he : cancelsEq A) (hn : ¬cancelsOrder A) :
    ∃ B C, (¬dom B C ∧ ¬dom C B) ∧ dom (joinE A B) (joinE A C) ∧
      ¬dom (joinE A C) (joinE A B) := by
  obtain ⟨B,C,hbc,hb⟩ := split_failure ((cancels_iff A).mp he)
    (fun hj => hn ((order_iff_J A).mpr hj))
  have hc : ¬dom (joinE A C) (joinE A B) := fun h => hb (he B C ⟨hbc,h⟩).1
  exact ⟨B,C,⟨hb,fun h => hc (join_mono A h)⟩,hbc,hc⟩

theorem independent_factorization (A : Exp X) :
    (allFactors A ↔ ¬ cycle (branch (merged A).W)) ∧
    (uniqueFactors A ↔ positiveColumn A.W) ∧ (uniqueFactors A ↔ cancelsEq A) ∧
    (uniqueExist A ↔ cancelsOrder A) ∧ (cancelsOrder A ↔ isJ A) ∧
    (cancelsOrder A ↔ hasInverse A) ∧
    (cancelsEq A → ¬cancelsOrder A →
      ∃ B C, (¬dom B C ∧ ¬dom C B) ∧ dom (joinE A B) (joinE A C) ∧
        ¬dom (joinE A C) (joinE A B)) :=
  ⟨existence A,uniqueness A,unique_iff A,(unique_factorization A).1,order_iff_J A,
    (unique_factorization A).2.2,strict_comparison⟩

end Info.Rank
