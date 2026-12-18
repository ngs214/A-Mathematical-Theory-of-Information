import Information.TablesJoin

noncomputable section
open scoped Classical
namespace Info.Tables
variable {X Z : Type} {E : Z → Z → Prop} {L P B : Set Z} {u v : Z}
variable {S : Z → Set X}

theorem last_exit (h : Route E L u v) (hu : u ∈ B) :
    v ∈ B ∨ ∃ i ∈ L, ∃ j ∈ L, i ∈ B ∧ j ∉ B ∧ E i j ∧ Route E (L \ B) j v := by
  induction h with
  | start => exact Or.inl hu
  | @step a b prev e hb ih =>
    by_cases h' : b ∈ B
    · exact Or.inl h'
    right
    rcases ih with hi|⟨i,hi,j,hj,hip,hjp,e',r⟩
    · exact ⟨a,prev.mem,b,hb,hi,h',e,Route.start ⟨hb,h'⟩⟩
    · exact ⟨i,hi,j,hj,hip,hjp,e',Route.step r e ⟨hb,h'⟩⟩

theorem cut_join (h : Tree E L)
    (he : ∀ i ∈ L, ∀ j ∈ L, E i j → ∀ P, Cut E L P i j →
      cover S (L ∩ P) ∩ cover S (L ∩ Pᶜ) = S i ∩ S j) :
    Join S E L := by
  refine ⟨h,fun x u hu v hv => ?_⟩
  let row := RowQuestions S L x
  let B := {i | Route E row u i}
  have hub : u ∈ B := Route.start hu
  rcases last_exit (h.connected _ hu.1 _ hv.1) hub with hvb|⟨i,hi,j,hj,hib,hjb,e,r⟩
  · exact hvb
  obtain ⟨P,hP⟩ := tree_cut h hi hj e
  have hvc : v ∈ Pᶜ := by
    apply r.closed Pᶜ hP.2.1
    intro a ha b hb hab hac
    intro hbp
    have eq := hP.2.2 b hb.1 a ha.1 (h.symmetric _ _ hab) hbp hac
    exact hb.2 (eq.1.symm ▸ hib)
  have hx : x ∈ S i ∩ S j := by
    rw [← he i hi j hj e P hP]
    exact ⟨⟨i,⟨hi,hP.1⟩,(show Route E row u i from hib).mem.2⟩,
      ⟨v,⟨hv.1,hvc⟩,hv.2⟩⟩
  exact (hjb (Route.step hib e ⟨hj,hx.2⟩)).elim

theorem join_iff_cuts (h : Tree E L) : Join S E L ↔
    ∀ i ∈ L, ∀ j ∈ L, E i j → ∀ P, Cut E L P i j →
      cover S (L ∩ P) ∩ cover S (L ∩ Pᶜ) = S i ∩ S j :=
  ⟨fun hj _ hi _ hk _ _ hp => hj.cut hi hk hp,cut_join h⟩

variable {Y : Z → Type} [∀ z, Fintype (Y z)] {W : Family X Y}

/-- Full supports. -/
theorem everywhere [Nonempty Z] :
    Admits (fun _ => Set.univ) W ↔ ∀ i j, Equivalent Set.univ (W i) (W j) := by
  constructor
  · intro h i j
    simpa using overlap h i j
  · intro h
    let z := Classical.arbitrary Z
    exact ⟨Y z,inferInstance,W z,fun i => h z i⟩

theorem two_questions [Fintype X] (a b : Z) (hab : ∀ i, i = a ∨ i = b) :
    Admits S W ↔ Equivalent (S a ∩ S b) (W a) (W b) := by
  constructor
  · exact fun h => overlap h a b
  · intro h
    obtain ⟨T,ht,ht'⟩ := paste h
    refine ⟨_,inferInstance,T,fun i => ?_⟩
    rcases hab i with rfl|rfl
    · exact ht
    · exact ht'

end Info.Tables
