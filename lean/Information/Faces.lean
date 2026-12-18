import Information.Chord
noncomputable section
open scoped Classical
namespace Info.Tables
variable {X Z : Type} {S : Z → Set X} {E : X → X → Prop} {C : Set X} {x y : X}

def Polygon (S : Z → Set X) (C : Set X) :=
  C.Nonempty ∧ Connected (touch S) C ∧ (∀ w ∈ C, (depsOf (touch S) C w).ncard = 2) ∧
  ∀ i, ∀ a ∈ C ∩ S i, ∀ b ∈ C ∩ S i, a ≠ b → C ∩ S i = {a,b}

lemma restore [Finite X] (h : alternate S C x y) : ∃ D ⊆ C, Polygon S D := by
  obtain ⟨hx,hy,e,ne,pair,r⟩ := h
  let F := deleteEdge (touch S) x y
  have symm : ∀ a b, F a b → F b a := fun _ _ k =>
    ⟨k.1.flip,fun t => k.2.2 ⟨t.2,t.1⟩,fun t => k.2.1 ⟨t.2,t.1⟩⟩
  obtain ⟨D,sub,hx',hy',conn,tri,deg⟩ := induced_path symm r
  refine ⟨D,sub,⟨x,hx'⟩,?_,?_,?_⟩
  · have ca : ∀ w ∈ D, Route (touch S) D x w := fun w hw =>
      (conn w hw).change (Set.Subset.refl _) (fun _ _ _ _ k => k.1)
    intro a ha b hb
    exact (ca a ha).turn.concat (ca b hb)
  · intro w hw
    have hh := deg w hw
    by_cases wx : w = x
    · subst w
      have eq : depsOf (touch S) D x = insert y (depsOf F D x) := by
        ext w
        constructor
        · rintro ⟨hw,wn,ew⟩
          by_cases wy : w = y
          · exact Or.inl wy
          exact Or.inr ⟨hw,wn,ew,fun t => wy t.2,fun t => ne t.1⟩
        rintro (rfl|k)
        · exact ⟨hy',Ne.symm ne,e⟩
        exact ⟨k.1,k.2.1,k.2.2.1⟩
      rw [eq,Set.ncard_insert_of_not_mem (fun k => k.2.2.2.1 ⟨rfl,rfl⟩)]
      simpa [ne] using hh
    by_cases wy : w = y
    · subst w
      have eq : depsOf (touch S) D y = insert x (depsOf F D y) := by
        ext w
        constructor
        · rintro ⟨hw,wn,ew⟩
          by_cases wx : w = x
          · exact Or.inl wx
          exact Or.inr ⟨hw,wn,ew,fun t => ne t.1.symm,fun t => wx t.2⟩
        rintro (rfl|k)
        · exact ⟨hx',ne,e.flip⟩
        exact ⟨k.1,k.2.1,k.2.2.1⟩
      rw [eq,Set.ncard_insert_of_not_mem (fun k => k.2.2.2.2 ⟨rfl,rfl⟩)]
      simpa [wx] using hh
    have eq : depsOf (touch S) D w = depsOf F D w := by
      ext a
      simp [depsOf,F,deleteEdge,wx,wy]
    rw [eq]
    simpa [wx,wy] using hh
  intro i a ha b hb ab
  refine Set.Subset.antisymm ?_ (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  intro c hc
  by_contra out
  have ca : c ≠ a := fun t => out (Or.inl t)
  have cb : c ≠ b := fun t => out (Or.inr t)
  have no : ¬ (x ∈ S i ∧ y ∈ S i) := by
    rintro ⟨hi,hj⟩
    have t : ∀ w ∈ D ∩ S i, w = x ∨ w = y := fun w hw => pair i hi hj w (sub hw.1) hw.2
    rcases t a ha with rfl|rfl <;> rcases t b hb with rfl|rfl <;>
      rcases t c hc with rfl|rfl <;> contradiction
  have lift : ∀ u ∈ S i, ∀ v ∈ S i, F u v := fun _ hu _ hv =>
    ⟨⟨i,hu,hv⟩,fun k => no ⟨k.1 ▸ hu,k.2 ▸ hv⟩,fun k => no ⟨k.2 ▸ hv,k.1 ▸ hu⟩⟩
  exact tri a ha.1 b hb.1 c hc.1 ab (Ne.symm cb) (Ne.symm ca)
    (lift _ ha.2 _ hb.2) (lift _ ha.2 _ hc.2) (lift _ hb.2 _ hc.2)

theorem exact_obstruction [Fintype X] [Fintype Z] [Nonempty Z] (h : ¬ ∃ E, Join S E Set.univ) :
    (∃ C, Polygon S C) ∨
    ∃ C : Set X, 3 ≤ C.ncard ∧ (∀ i, ¬ C ⊆ S i) ∧ (∀ x ∈ C, ∃ i, C ∩ S i = C \ {x}) := by
  by_cases hc : conformal S
  · obtain ⟨_,_,_,alt⟩ := alternate_of_conformal h hc
    obtain ⟨C,_,k⟩ := restore alt
    exact Or.inl ⟨C,k⟩
  obtain ⟨C,hs,hn,he⟩ := simplex hc
  refine Or.inr ⟨C,hs,hn,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := he x hx
  refine ⟨i,Set.Subset.antisymm ?_ (fun _ k => ⟨k.1,hi k⟩)⟩
  intro w hw
  refine ⟨hw.1,?_⟩
  intro eq
  apply hn i
  intro y hy
  by_cases e : y = x
  · exact (show w = x from eq).trans e.symm ▸ hw.2
  exact hi ⟨hy,e⟩
end Info.Tables
