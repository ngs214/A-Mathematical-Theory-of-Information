import Information.RankRepeated

/-! T7(i). The row of a factor that reveals one branch distinguishes
    the states there and must be constant on each other branch. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X] [Nonempty X] {A : Exp X}

lemma factors_forest (hr : reducedExp A) (ha : allFactors A) : gForest (branch A.W) := by
  intro y
  obtain ⟨B,hB⟩ := reveal_factor A ha y
  let v : ↥(branch A.W y) → Info.Law B.Y := fun i => B.W i.val
  have hinj : Function.Injective v := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    exact (reveal_pair hB i j hn y i.2 j.2).mpr ⟨i.2,j.2⟩ h
  let f : Info.Law B.Y → X := fun p =>
    if h : ∃ i, v i = p then h.choose.val else Classical.arbitrary X
  refine ⟨f ∘ B.W,?_,?_⟩
  · intro i hi
    have hh : ∃ j, v j = B.W i := ⟨⟨i,hi⟩,rfl⟩
    simp only [Function.comp_apply,f,dif_pos hh]
    exact congrArg Subtype.val (hinj (show v hh.choose = v ⟨i,hi⟩ from hh.choose_spec))
  · intro z hz i hi j hj
    apply congrArg f
    by_contra hn
    have hne : i ≠ j := fun e => hn (congrArg _ e)
    obtain ⟨hi',hj'⟩ := (reveal_pair hB i j hne z hi hj).mp hn
    exact hz (no_repeated hr ha z y (Set.Subset.antisymm
      (common_support ha _ _ _ _ hne hi hj hi' hj')
      (common_support ha _ _ _ _ hne hi' hj' hi hj)) _ _ hne hi hj)

theorem existence (A : Exp X) : allFactors A ↔ ¬ cycle (branch (merged A).W) := by
  rw [← forest_iff]
  exact ⟨fun h => factors_forest (merged_reduced A) (factors_transfer (merged_iso A) h),
    fun h => factors_transfer (Equivalent.symm (merged_iso A)) (forest_factors _ h)⟩

def spine (A : Exp X) (y : A.Y) :=
  (∀ i, 0 < (A.W i).p y) ∧ ∀ z, y ≠ z → (branch A.W z).Subsingleton

omit [Fintype X] [Nonempty X] in
lemma spine_forest {y : A.Y} (hs : spine A y) : gForest (branch A.W) := by
  intro v
  by_cases h : y = v
  · subst v
    exact ⟨id,fun _ _ => rfl,fun z hz i hi j hj => hs.2 z hz hi hj⟩
  · by_cases hv : (branch A.W v).Nonempty
    · obtain ⟨x,hx⟩ := hv
      exact ⟨fun _ => x,fun _ hi => hs.2 v h hx hi,fun _ _ _ _ _ _ => rfl⟩
    · rcases isEmpty_or_nonempty X with hX | hX
      · exact ⟨id,fun _ _ => rfl,fun _ _ x => isEmptyElim x⟩
      exact ⟨fun _ => Classical.arbitrary X,fun x hx => (hv ⟨x,hx⟩).elim,fun _ _ _ _ _ _ => rfl⟩

omit [Fintype X] [Nonempty X] in
lemma forest_spine (hf : gForest (branch A.W)) (y : A.Y) (hy : ∀ i, 0 < (A.W i).p y) :
    spine A y := by
  obtain ⟨g,hg,hg'⟩ := hf y
  exact ⟨hy,fun z hz i hi j hj => (hg i (hy i)).symm.trans
    ((hg' z hz i hi j hj).trans (hg j (hy j)))⟩

end Info.Rank
