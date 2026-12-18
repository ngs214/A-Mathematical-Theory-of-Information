import Information.TablesCut

noncomputable section
open scoped Classical
namespace Info.Tables

variable {X Z : Type} {S : Z → Set X} {L : Set Z} {C : Set X} {u v w : Z}

def strip (S : Z → Set X) (C : Set X) := fun i => S i ∩ C
def Reduced (S : Z → Set X) (C : Set X) (L : Set Z) :=
  L.Nonempty ∧ (∀ i, ∃ j ∈ L, S i ∩ C ⊆ S j) ∧ ¬ ∃ E, Join (strip S C) E L

def addEnd (E : Z → Z → Prop) (v u : Z) :=
  fun i j => (i ≠ v ∧ j ≠ v ∧ E i j) ∨ (i = v ∧ j = u) ∨ (i = u ∧ j = v)

theorem attach_connected {E : Z → Z → Prop} {A : Set Z} (h : Connected E (A \ {v}))
    (hu : u ≠ v) (ha : v ∈ A → u ∈ A) : Connected (addEnd E v u) A := by
  apply by_cut.mpr
  intro B hB i hi j hj hib
  let f := fun x => if x = v then u else x
  have mem : ∀ a ∈ A, f a ∈ A \ {v} := by
    intro a ha'
    by_cases he : a = v
    · subst a; simp [f,ha ha',hu]
    · simp [f,he,ha']
  have k : ∀ a ∈ A, f a ∈ B ↔ a ∈ B := by
    intro a ha'
    by_cases he : a = v
    · subst a
      simp only [f,if_true]
      exact ⟨hB _ (ha ha') _ ha' (Or.inr (Or.inr ⟨rfl,rfl⟩)),
        hB _ ha' _ (ha ha') (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
    · simp [f,he]
  apply (k j hj).mp
  exact (h _ (mem i hi) _ (mem j hj)).closed _ ((k i hi).mpr hib) (fun _ hx _ hy e =>
    hB _ hx.1 _ hy.1 (Or.inl ⟨hx.2,hy.2,e⟩))

theorem no_route_of_cut {E : Z → Z → Prop} {P : Set Z} (h : Cut E L P u v) :
    ¬ Route (deleteEdge E u v) L u v := by
  intro r
  apply h.2.1
  apply r.closed P h.1
  intro i hi j hj e hip
  by_contra hjp
  exact e.2.1 (h.2.2 i hi j hj e.1 hip hjp)

theorem attach_tree {E : Z → Z → Prop} (h : Tree E (L \ {v}))
    (hu : u ∈ L) (hn : u ≠ v) : Tree (addEnd E v u) L := by
  refine ⟨⟨_,hu⟩,?_,attach_connected h.connected hn (fun _ => hu),?_⟩
  · intro i j e
    rcases e with ⟨hi,hj,e⟩|⟨hi,hj⟩|⟨hi,hj⟩
    · exact Or.inl ⟨hj,hi,h.symmetric _ _ e⟩
    · exact Or.inr (Or.inr ⟨hj,hi⟩)
    · exact Or.inr (Or.inl ⟨hj,hi⟩)
  · intro i hi j hj e
    rcases e with ⟨hi',hj',e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨P,hP⟩ := tree_cut h ⟨hi,hi'⟩ ⟨hj,hj'⟩ e
      let P' : Set Z := {x | if x = v then u ∈ P else x ∈ P}
      have hp : ∀ x, x ≠ v → (x ∈ P' ↔ x ∈ P) := fun x hx => by simp [P',hx]
      apply no_route_of_cut (P := P')
      refine ⟨(hp _ hi').mpr hP.1,fun k => hP.2.1 ((hp _ hj').mp k),?_⟩
      intro a ha b hb e' h₁ h₂
      rcases e' with ⟨ha',hb',e'⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hP.2.2 a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ e' ((hp _ ha').mp h₁)
          (fun k => h₂ ((hp _ hb').mpr k))
      · simp [P',hn] at h₁ h₂; contradiction
      · simp [P',hn] at h₁ h₂; contradiction
    · apply no_route_of_cut (P := {i})
      refine ⟨rfl,hn,?_⟩
      intro a _ b _ e' ha hb
      rcases e' with ⟨h₁,_,_⟩|k|⟨_,h₂⟩
      · exact (h₁ ha).elim
      · exact k
      · exact (hb h₂).elim
    · apply no_route_of_cut (P := ({j} : Set Z)ᶜ)
      refine ⟨hn,fun h' => h' rfl,?_⟩
      intro a _ b _ e' ha hb
      rcases e' with ⟨_,h₁,_⟩|⟨h₂,_⟩|k
      · exact (hb h₁).elim
      · exact (ha h₂).elim
      · exact k

theorem attach_join {E : Z → Z → Prop} (h : Join S E (L \ {v}))
    (hu : u ∈ L) (hn : u ≠ v) (hs : S v ⊆ S u) : Join S (addEnd E v u) L := by
  refine ⟨attach_tree h.1 hu hn,fun x => ?_⟩
  have eq : RowQuestions S L x \ {v} = RowQuestions S (L \ {v}) x := by
    ext z
    exact ⟨fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩⟩
  exact attach_connected (eq.symm ▸ h.2 x) hn (fun hv => ⟨hu,hs hv.2⟩)

theorem Reduced.remove_question (h : Reduced S C L)
    (hu : u ∈ L) (hn : u ≠ v) (hs : S v ∩ C ⊆ S u) : Reduced S C (L \ {v}) := by
  refine ⟨⟨u,hu,hn⟩,?_,?_⟩
  · intro i
    obtain ⟨j,hj,hij⟩ := h.2.1 i
    by_cases e : j = v
    · subst j
      exact ⟨u,⟨hu,hn⟩,fun _ hx => hs ⟨hij hx,hx.2⟩⟩
    · exact ⟨j,⟨hj,e⟩,hij⟩
  · rintro ⟨E,he⟩
    exact h.2.2 ⟨_,attach_join he hu hn (fun _ hx => ⟨hs hx,hx.2⟩)⟩

theorem Reduced.remove_state (h : Reduced S C L) {x : X}
    (hs : (RowQuestions S L x).Subsingleton) : Reduced S (C \ {x}) L := by
  refine ⟨h.1,?_,?_⟩
  · intro i
    obtain ⟨j,hj,hij⟩ := h.2.1 i
    exact ⟨j,hj,fun _ hk => hij ⟨hk.1,hk.2.1⟩⟩
  · rintro ⟨E,he⟩
    apply h.2.2
    refine ⟨E,he.1,fun y => ?_⟩
    by_cases e : y = x
    · subst y
      intro i hi j hj
      have eq : i = j := hs (show i ∈ RowQuestions S L x from ⟨hi.1,hi.2.1⟩)
        (show j ∈ RowQuestions S L x from ⟨hj.1,hj.2.1⟩)
      subst j
      exact Route.start hi
    · have eq : RowQuestions (strip S C) L y = RowQuestions (strip S (C \ {x})) L y := by
        ext i; simp [RowQuestions,strip,e]
      rw [eq]; exact he.2 y

end Info.Tables
