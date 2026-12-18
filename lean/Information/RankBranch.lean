import Information.RankDirections

/-! L5. Products can be cancelled separately on the surviving states,
    while simulators may depend on the observed branch. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
variable (K : Channel X Y) (B : Channel X Z) (C : Channel X T)

def positiveColumn := ∃ y, ∀ i, 0 < (K i).p y
def branch (y : Y) : Set X := {i | 0 < (K i).p y}

lemma hell_pos (hy : positiveColumn K) (t : X → ℝ) : 0 < hell K t := by
  obtain ⟨y,h⟩ := hy
  exact sum_pos' (fun z _ => prod_nonneg fun i _ => rpow_nonneg ((K i).nonneg _) _)
    ⟨y,mem_univ _,prod_pos (fun i _ => rpow_pos_of_pos (h i) _)⟩

lemma cancel_pos [Nonempty X] (hy : positiveColumn K)
    (h : Equivalent Set.univ (sameProduct K B) (sameProduct K C)) :
    Equivalent Set.univ B C := by
  apply (hell_complete B C).mpr
  intro t ht ht'
  have he := (hell_complete _ _).mp h t ht ht'
  rw [hell_product,hell_product] at he
  exact mul_left_cancel₀ (hell_pos K hy t).ne' he

omit [Fintype X] in
lemma restrict_supplies (S : Set X) :
    Supplies S B C ↔ Supplies Set.univ (fun i : S => B i.1) (fun i : S => C i.1) := by
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D,fun i _ => hD i.1 i.2⟩
  · rintro ⟨D,hD⟩
    exact ⟨D,fun i hi => hD ⟨i,hi⟩ (Set.mem_univ _)⟩

omit [Fintype X] in
lemma restrict_equiv (S : Set X) :
    Equivalent S B C ↔ Equivalent Set.univ (fun i : S => B i.1) (fun i : S => C i.1) :=
  and_congr (restrict_supplies B C S) (restrict_supplies C B S)

omit [Fintype X] in
lemma branch_sim (h : ∀ y, Supplies (branch K y) B C) :
    Supplies Set.univ (sameProduct K B) (sameProduct K C) := by
  choose D hD using h
  let L : Channel (Y × Z) (Y × T) := fun z => (Info.Law.pure z.1).prod (D z.1 z.2)
  refine ⟨L, fun i _ w => ?_⟩
  simp only [Fintype.sum_prod_type, L, Info.Law.prod, Info.Law.pure,
    sameProduct, ite_mul, one_mul, zero_mul, mul_zero, mul_ite, ite_sum_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  by_cases he : 0 < (K i).p w.1
  · rw [hD w.1 i he w.2,mul_sum]
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  · simp [le_antisymm (le_of_not_gt he) ((K i).nonneg w.1)]

theorem branch_cancellation [Nonempty X] :
    Equivalent Set.univ (sameProduct K B) (sameProduct K C) ↔
    ∀ y, Equivalent (branch K y) B C := by
  constructor
  · intro h y
    let S := branch K y
    by_cases hs : Nonempty S
    · have he : Equivalent S (sameProduct K B) (sameProduct K C) :=
        ⟨h.1.mono (Set.subset_univ _),h.2.mono (Set.subset_univ _)⟩
      apply (restrict_equiv B C S).mpr
      exact cancel_pos (fun i : S => K i.1) (fun i : S => B i.1) (fun i : S => C i.1)
        ⟨y,fun i => i.2⟩ ((restrict_equiv _ _ _).mp he)
    · let x := Classical.arbitrary X
      exact ⟨⟨fun _ => C x,fun i hi => (hs ⟨⟨i,hi⟩⟩).elim⟩,
        ⟨fun _ => B x,fun i hi => (hs ⟨⟨i,hi⟩⟩).elim⟩⟩
  · intro h
    exact ⟨branch_sim K B C (fun y => (h y).1), branch_sim K C B (fun y => (h y).2)⟩

end Info.Rank
