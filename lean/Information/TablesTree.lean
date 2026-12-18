import Information.TablesPaste
noncomputable section
open scoped Classical
namespace Info.Tables
variable {X Z : Type} {E : Z → Z → Prop} {L P J : Set Z} {u v : Z}

/-- A walk staying entirely in a set of vertices. -/
inductive Route (E : Z → Z → Prop) (L : Set Z) (u : Z) : Z → Prop
  | start (h : u ∈ L) : Route E L u u
  | step {i j} (prev : Route E L u i) (e : E i j) (h : j ∈ L) : Route E L u j

def Connected (E : Z → Z → Prop) (L : Set Z) :=
  ∀ i ∈ L, ∀ j ∈ L, Route E L i j

theorem Route.mem (h : Route E L u v) : v ∈ L := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

theorem Route.closed (h : Route E L u v) (P : Set Z) (hu : u ∈ P)
    (hc : ∀ i ∈ L, ∀ j ∈ L, E i j → i ∈ P → j ∈ P) : v ∈ P := by
  induction h with
  | start => exact hu
  | step prev e hj ih => exact hc _ prev.mem _ hj e ih

theorem by_cut : Connected E L ↔
    ∀ P : Set Z, (∀ i ∈ L, ∀ j ∈ L, E i j → i ∈ P → j ∈ P) →
      ∀ i ∈ L, ∀ j ∈ L, i ∈ P → j ∈ P := by
  constructor
  · intro h P hP i hi j hj hip
    exact (h i hi j hj).closed P hip hP
  · intro h i hi j hj
    exact h {a | Route E L i a} (fun _ _ _ hk e ha => Route.step ha e hk)
      _ hi _ hj (Route.start hi)

def deleteEdge (E : Z → Z → Prop) (u v : Z) (i j : Z) :=
  E i j ∧ ¬(i = u ∧ j = v) ∧ ¬(i = v ∧ j = u)

/-- Standard, nonrecursive characterization of a tree by deletion of each edge. -/
structure Tree (E : Z → Z → Prop) (L : Set Z) : Prop where
  nonempty : L.Nonempty
  symmetric : ∀ i j, E i j → E j i
  connected : Connected E L
  bridge : ∀ i ∈ L, ∀ j ∈ L, E i j → ¬Route (deleteEdge E i j) L i j

def Cut (E : Z → Z → Prop) (L P : Set Z) (u v : Z) :=
  u ∈ P ∧ v ∉ P ∧ ∀ i ∈ L, ∀ j ∈ L, E i j → i ∈ P → j ∉ P → i = u ∧ j = v

theorem tree_cut (h : Tree E L) (hu : u ∈ L) (hv : v ∈ L) (e : E u v) :
    ∃ P : Set Z, Cut E L P u v := by
  let P := {i | Route (deleteEdge E u v) L u i}
  have hv' : v ∉ P := h.bridge _ hu _ hv e
  refine ⟨P,Route.start hu,hv',?_⟩
  intro i hi j hj hij hip hjp
  by_contra ne
  exact hjp (Route.step hip ⟨hij,ne,fun eq => hv' (eq.1 ▸ hip)⟩ hj)

theorem Cut.flip (h : Cut E L P u v) (hs : ∀ i j, E i j → E j i) :
    Cut E L Pᶜ v u := by
  refine ⟨h.2.1,fun e => e h.1,?_⟩
  intro i hi j hj hij hip hjp
  have he := h.2.2 j hj i hi (hs _ _ hij) (by simpa using hjp) hip
  exact ⟨he.2,he.1⟩

theorem cut_restrict (hs : ∀ i j, E i j → E j i) (h : Cut E L P u v)
    (hj : J ⊆ L) (hc : Connected E J) : Connected E (J ∩ P) := by
  apply by_cut.mpr
  intro B hB i hi j hj' hib
  let B' := {a | if a ∈ P then a ∈ B else u ∈ B}
  have k : ∀ a ∈ J, ∀ b ∈ J, E a b → a ∈ B' → b ∈ B' := by
    intro a ha b hb hab
    by_cases h₁ : a ∈ P <;> by_cases h₂ : b ∈ P
    · simpa [B',h₁,h₂] using hB a ⟨ha,h₁⟩ b ⟨hb,h₂⟩ hab
    · have he := h.2.2 a (hj ha) b (hj hb) hab h₁ h₂
      simp [B',h₁,h₂,he.1,h.1]
    · have he := h.2.2 b (hj hb) a (hj ha) (hs _ _ hab) h₂ h₁
      simp [B',h₁,h₂,he.1,h.1]
    · simp [B',h₁,h₂]
  have f := by_cut.mp hc B' k i hi.1 j hj'.1
  simpa [B',hi.2,hj'.2] using f (by simpa [B',hi.2] using hib)

theorem Route.weaken (h : Route E J u v) (hj : J ⊆ L) : Route E L u v := by
  induction h with
  | start h => exact Route.start (hj h)
  | step _ e h ih => exact Route.step ih e (hj h)

theorem Tree.side (h : Tree E L) (hu : u ∈ L) (he : Cut E L P u v) :
    Tree E (L ∩ P) :=
  ⟨⟨u,hu,he.1⟩,h.symmetric,cut_restrict h.symmetric he (Set.Subset.refl _) h.connected,
    fun _ hi _ hj e r => h.bridge _ hi.1 _ hj.1 e (r.weaken Set.inter_subset_left)⟩

def RowQuestions (S : Z → Set X) (L : Set Z) (x : X) :=
  {z | z ∈ L ∧ x ∈ S z}

/-- Exactly the connected-subtree condition, expressed by walks in the induced graph. -/
def Join (S : Z → Set X) (E : Z → Z → Prop) (L : Set Z) :=
  Tree E L ∧ ∀ x, Connected E (RowQuestions S L x)

variable {S : Z → Set X}

theorem Join.side (h : Join S E L) (hu : u ∈ L) (he : Cut E L P u v) :
    Join S E (L ∩ P) := by
  refine ⟨h.1.side hu he,fun x => ?_⟩
  have eq : RowQuestions S (L ∩ P) x = RowQuestions S L x ∩ P := by
    ext z
    exact ⟨fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩⟩
  rw [eq]
  exact cut_restrict h.1.symmetric he (fun _ hi => hi.1) (h.2 x)

def cover (S : Z → Set X) (L : Set Z) := {x | ∃ z ∈ L, x ∈ S z}

theorem Join.cut (h : Join S E L) (hu : u ∈ L) (hv : v ∈ L) (he : Cut E L P u v) :
    cover S (L ∩ P) ∩ cover S (L ∩ Pᶜ) = S u ∩ S v := by
  ext x
  constructor
  · rintro ⟨⟨i,⟨hi,hi'⟩,hx⟩,⟨j,⟨hj,hj'⟩,hy⟩⟩
    by_contra H
    apply hj'
    apply (h.2 x i ⟨hi,hx⟩ j ⟨hj,hy⟩).closed P hi'
    intro a ha b hb e ha'
    by_contra hb'
    obtain ⟨rfl,rfl⟩ := he.2.2 a ha.1 b hb.1 e ha' hb'
    exact H ⟨ha.2,hb.2⟩
  · exact fun hx => ⟨⟨u,⟨hu,he.1⟩,hx.1⟩,⟨v,⟨hv,he.2.1⟩,hx.2⟩⟩

theorem Tree.edge (h : Tree E L) (hn : ¬ L.Subsingleton) :
    ∃ u ∈ L, ∃ v ∈ L, E u v := by
  obtain ⟨i,hi,j,hj,hij⟩ := Set.not_subsingleton_iff.mp hn
  cases h.connected _ hi _ hj with
  | start => contradiction
  | step prev e hj => exact ⟨_,prev.mem,_,hj,e⟩

end Info.Tables
