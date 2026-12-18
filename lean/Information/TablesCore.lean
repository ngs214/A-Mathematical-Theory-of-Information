import Information.TablesReduce

noncomputable section
open scoped Classical
namespace Info.Tables

variable {X Z : Type} {S : Z → Set X} {C : Set X} {L : Set Z}
def touch (S : Z → Set X) (x y : X) := ∃ i, x ∈ S i ∧ y ∈ S i
def clique (S : Z → Set X) (C : Set X) := ∀ x ∈ C, ∀ y ∈ C, touch S x y
def neighbors (S : Z → Set X) (C : Set X) (x : X) := {y | y ∈ C ∧ touch S x y}
def simplicial (S : Z → Set X) (C : Set X) (x : X) := clique S (neighbors S C x)
def conformal (S : Z → Set X) := ∀ C, clique S C → ∃ i, C ⊆ S i

theorem touch.flip {x y : X} (h : touch S x y) : touch S y x := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨i,hj,hi⟩

theorem tiny_join (h : L.Nonempty) (he : L.Subsingleton) (S : Z → Set X) :
    ∃ E, Join S E L := by
  refine ⟨fun _ _ => False,⟨h,fun _ _ => id,?_,fun _ _ _ _ f => f.elim⟩,?_⟩
  · intro i hi j hj
    rw [he hj hi]
    exact Route.start hi
  · intro x i hi j hj
    rw [he hj.1 hi.1]
    exact Route.start hi

variable [Fintype X] [Fintype Z] [Nonempty Z]

omit [Fintype X] [Fintype Z] [Nonempty Z] in
theorem reduced_start [Nonempty Z] (h : ¬ ∃ E, Join S E Set.univ) :
    Reduced S Set.univ Set.univ := by
  refine ⟨Set.univ_nonempty,fun i => ⟨i,Set.mem_univ _,Set.inter_subset_left⟩,?_⟩
  rw [show strip S Set.univ = S by ext; simp [strip]]
  exact h

omit [Fintype X] [Fintype Z] [Nonempty Z] in
theorem Reduced.nontrivial (h : Reduced S C L) : ¬ L.Subsingleton :=
  fun hs => h.2.2 (tiny_join h.1 hs _)

theorem bad_core (h : ¬ ∃ E, Join S E Set.univ) :
    ∃ C L, Reduced S C L ∧
      (∀ i ∈ L, ∀ j ∈ L, S i ∩ C ⊆ S j → i = j) ∧
      ∀ x ∈ C, ¬ (RowQuestions S L x).Subsingleton := by
  have ex : ∃ n : ℕ, ∃ C L, Reduced S C L ∧ C.ncard + L.ncard = n :=
    ⟨_,_,_,reduced_start h,rfl⟩
  obtain ⟨C,L,hR,he⟩ := Nat.find_spec ex
  refine ⟨C,L,hR,?_,?_⟩
  · intro i hi j hj hsub
    by_contra ne
    have h' := hR.remove_question hj (Ne.symm ne) hsub
    have hl : (L \ {i}).ncard < L.ncard := Set.ncard_lt_ncard
      ⟨Set.diff_subset,fun sub => (sub hi).2 rfl⟩
    have hb := Nat.find_min' ex (m := C.ncard + (L \ {i}).ncard) ⟨_,_,h',rfl⟩
    omega
  · intro x hx hs
    have h' := hR.remove_state hs
    have hl : (C \ {x}).ncard < C.ncard := Set.ncard_lt_ncard
      ⟨Set.diff_subset,fun sub => (sub hx).2 rfl⟩
    have hb := Nat.find_min' ex (m := (C \ {x}).ncard + L.ncard) ⟨_,_,h',rfl⟩
    omega

theorem bad_simplicial (h : ¬ ∃ E, Join S E Set.univ) (hc : conformal S) :
    ∃ C : Set X, C.Nonempty ∧ ∀ x ∈ C, ¬ simplicial S C x := by
  obtain ⟨C,L,hR,hsub,hs⟩ := bad_core h
  refine ⟨C,?_,?_⟩
  · by_contra he
    apply hR.nontrivial
    intro i hi j hj
    exact hsub i hi j hj (fun x hx => (he ⟨x,hx.2⟩).elim)
  · intro x hx hk
    obtain ⟨i,hi⟩ := hc _ hk
    obtain ⟨j,hj,hij⟩ := hR.2.1 i
    have hu : ∀ k ∈ RowQuestions S L x, k = j := by
      intro k hk'
      exact hsub k hk'.1 j hj (fun y hy => hij ⟨hi ⟨hy.2,k,hk'.2,hy.1⟩,hy.2⟩)
    exact hs x hx (fun _ h₁ _ h₂ => (hu _ h₁).trans (hu _ h₂).symm)

omit [Fintype Z] in
theorem simplex (h : ¬ conformal S) : ∃ C : Set X, 3 ≤ C.ncard ∧
    (∀ i, ¬ C ⊆ S i) ∧ (∀ x ∈ C, ∃ i, C \ {x} ⊆ S i) := by
  have e : ∃ n : ℕ, ∃ C : Set X, clique S C ∧ (∀ i, ¬ C ⊆ S i) ∧ C.ncard = n := by
    unfold conformal at h
    push_neg at h
    obtain ⟨D,hD,k⟩ := h
    exact ⟨_,D,hD,k,rfl⟩
  obtain ⟨C,hc,hn,he⟩ := Nat.find_spec e
  have k : ∀ x ∈ C, ∃ i, C \ {x} ⊆ S i := by
    intro x hx
    by_contra! he'
    have h' : clique S (C \ {x}) := fun _ ha _ hb => hc _ ha.1 _ hb.1
    have lt : (C \ {x}).ncard < C.ncard :=
      Set.ncard_lt_ncard ⟨Set.diff_subset,fun sub => (sub hx).2 rfl⟩
    exact (not_le.mpr (lt.trans_eq he)) (Nat.find_min' e ⟨_,h',he',rfl⟩)
  refine ⟨C,?_,hn,k⟩
  have nx : ∀ i, ∃ x ∈ C, x ∉ S i := fun i => Set.not_subset.mp (hn i)
  obtain ⟨x,hx,_⟩ := nx (Classical.arbitrary Z)
  obtain ⟨i,hi,_⟩ := hc x hx x hx
  obtain ⟨y,hy,hy'⟩ := nx i
  obtain ⟨j,hj,hj'⟩ := hc x hx y hy
  obtain ⟨z,hz,hz'⟩ := nx j
  have hxy : y ≠ x := fun e => hy' (e.symm ▸ hi)
  have hzx : z ≠ x := fun e => hz' (e.symm ▸ hj)
  have hzy : z ≠ y := fun e => hz' (e.symm ▸ hj')
  have hsub : ({z,y,x} : Set X) ⊆ C := by
    rintro a (rfl|rfl|rfl) <;> assumption
  have hl := Set.ncard_le_ncard hsub
  simpa [Set.ncard_insert_of_not_mem,hxy,hzx,hzy] using hl

end Info.Tables
