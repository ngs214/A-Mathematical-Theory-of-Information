import Information.RankDivision

/-! Private output mass and the explicit quotient by a disclosure experiment. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

lemma constant_supply [Nonempty X] (S : Set X) (K : Channel X Y) (B : Channel X Z)
    (hc : ∀ i ∈ S, ∀ j ∈ S, B i = B j) : Supplies S K B := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    refine ⟨fun _ => B i,fun j hj z => ?_⟩
    rw [hc j hj i hi,← sum_mul,(K j).total,one_mul]
  · exact ⟨fun _ => B (Classical.arbitrary X),fun j hj => (h ⟨j,hj⟩).elim⟩

lemma augments_nothing [Fintype X] [Nonempty X] (A B : Exp X) :
    iso (joinE A B) A ↔ ∀ y, ∀ i ∈ branch A.W y, ∀ j ∈ branch A.W y, B.W i = B.W j := by
  let C : Exp X := ⟨Unit,fun _ => Info.Law.pure ()⟩
  have h : iso (joinE A C) A := linked_left (fun _ => Info.Law.pure ()) _ (fun _ _ _ _ => rfl)
  constructor
  · intro he y i hi j hj
    have hh := (branch_cancellation _ _ _).mp (Equivalent.trans he h.symm) y
    obtain ⟨D,hD⟩ := hh.2
    have hp : (B.W i).p = (B.W j).p := funext fun z => (hD i hi z).trans (hD j hj z).symm
    exact (by
      have hh : ∀ p q : Info.Law B.Y, p.p = q.p → p = q := by
        rintro ⟨p,_,_⟩ ⟨q,_,_⟩ he
        congr
      exact hh _ _ hp)
  · intro hc
    apply Equivalent.trans _ h
    apply (branch_cancellation _ _ _).mpr
    exact fun y => ⟨constant_supply _ _ _ (fun _ _ _ _ => rfl),constant_supply _ _ _ (hc y)⟩

lemma private_source {K : Channel X Y} {C : Channel X Z} {E : Channel Y Z}
    (he : On Set.univ K C E) {y : Y} {z : Z} (hy : 0 < (E y).p z) :
    branch K y ⊆ branch C z := by
  intro i hi
  change 0 < (C i).p z
  rw [he i (Set.mem_univ _)]
  exact (mul_pos hi hy).trans_le (single_le_sum (f:=fun v => (K i).p v * (E v).p z)
    (fun v _ => mul_nonneg ((K i).nonneg _) ((E v).nonneg _)) (mem_univ y))

variable [Fintype X] [Nonempty X]

lemma quotient_explicit (a : X → ℝ) (ha : validA a) (D : Exp X)
    (E : Channel D.Y (Option X)) (h : On Set.univ D.W (disclose a ha).W E) :
    (∀ z i, 0 < (E z).p (some i) → branch D.W z ⊆ {i}) ∧
    (∀ i, ∑ z, (D.W i).p z * (E z).p (some i) = 1 - a i) ∧
    ∃ Q ∈ factors (disclose a ha) D, ∃ e : D.Y ≃ Q.Y,
      ∀ i z, (Q.W i).p (e z) = (D.W i).p z * (E z).p none / a i := by
  have ht (i : X) : a i = ∑ z, (D.W i).p z * (E z).p none := h i (Set.mem_univ _) none
  let Q : Exp X := ⟨D.Y,fun i =>
    ⟨fun z => (D.W i).p z * (E z).p none / a i,
      fun z => div_nonneg (mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) (ha i).1.le,
      by rw [← sum_div,← ht,div_self (ha i).1.ne']⟩⟩
  let W : Option X → Channel X D.Y := fun y =>
    match y with
    | none => Q.W
    | some j => fun i => if he : 0 < ((disclose a ha).W i).p (some j) then
        ⟨fun z => (D.W i).p z * (E z).p (some j) / ((disclose a ha).W i).p (some j),
         fun z => div_nonneg (mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) he.le,
         by rw [← sum_div,← h i (Set.mem_univ _),div_self he.ne']⟩ else D.W i
  have hs (i j : X) (hj : j ∈ branch (disclose a ha).W (some i)) : j = i := by
    by_contra hn
    simp [branch,disclose,Ne.symm hn] at hj
  refine ⟨fun z i hz j hj => hs i j (private_source h hz hj),?_,Q,?_,Equiv.refl _,fun _ _ => rfl⟩
  · intro i
    simpa [disclose] using (h i (Set.mem_univ _) (some i)).symm
  apply Equivalent.trans (refine_iso _ _ W ?_)
  · apply linked_right E
    intro i _ y z
    change ((disclose a ha).W i).p y * (W y i).p z = _
    cases y with
    | none => exact mul_div_cancel₀ _ (ha i).1.ne'
    | some j =>
      by_cases he : 0 < ((disclose a ha).W i).p (some j)
      · simp [W,he,mul_div_cancel₀ _ he.ne']
      · have hz := single_le_sum (s:=univ) (f:=fun z => (D.W i).p z * (E z).p (some j))
          (fun z _ => mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _)) (mem_univ z)
        rw [← h i (Set.mem_univ _)] at hz
        rw [le_antisymm (le_of_not_gt he) (Info.Law.nonneg _ _),zero_mul]
        exact le_antisymm (mul_nonneg ((D.W i).nonneg _) ((E z).nonneg _))
          (hz.trans (le_of_not_gt he))
  · intro y
    cases y with
    | none => exact Equivalent.refl _ _
    | some j =>
      exact ⟨constant_supply _ _ _ (fun i hi k hk => congrArg _ ((hs j i hi).trans (hs j k hk).symm)),
        constant_supply _ _ _ (fun i hi k hk => congrArg _ ((hs j i hi).trans (hs j k hk).symm))⟩

end Info.Rank
