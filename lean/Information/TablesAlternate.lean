import Information.TablesSeparator
noncomputable section
open scoped Classical
namespace Info.Tables
variable {X Z : Type} {S : Z → Set X} {C : Set X} {u v : X}

def alternate (S : Z → Set X) (C : Set X) (u v : X) :=
  u ∈ C ∧ v ∈ C ∧ touch S u v ∧ u ≠ v ∧
    (∀ i, u ∈ S i → v ∈ S i → ∀ x ∈ C, x ∈ S i → x = u ∨ x = v) ∧
    Route (deleteEdge (touch S) u v) C u v

theorem Route.change {E F : X → X → Prop} {D : Set X} (h : Route E C u v)
    (hd : C ⊆ D) (he : ∀ i ∈ C, ∀ j ∈ C, E i j → F i j) : Route F D u v := by
  induction h with
  | start h => exact Route.start (hd h)
  | step prev e hj ih => exact Route.step ih (he _ prev.mem _ hj e) (hd hj)

theorem Route.first {A : Set X} {x y : X} (h : Route (touch S) A x y) (hy : touch S u y) :
    ∃ z ∈ A, touch S u z ∧ Route (touch S) {a | a ∈ A ∧ (a = z ∨ ¬ touch S u a)} x z := by
  have aux : (∃ z ∈ A, touch S u z ∧
      Route (touch S) {a | a ∈ A ∧ (a = z ∨ ¬ touch S u a)} x z) ∨
      Route (touch S) {a | a ∈ A ∧ ¬ touch S u a} x y := by
    clear hy
    induction h with
    | start hx =>
      by_cases ht : touch S u x
      · exact Or.inl ⟨x,hx,ht,Route.start ⟨hx,Or.inl rfl⟩⟩
      · exact Or.inr (Route.start ⟨hx,ht⟩)
    | @step i j prev e hj ih =>
      rcases ih with he|r
      · exact Or.inl he
      by_cases ht : touch S u j
      · exact Or.inl ⟨j,hj,ht,Route.step (r.weaken (fun _ hk => ⟨hk.1,Or.inr hk.2⟩))
          e ⟨hj,Or.inl rfl⟩⟩
      · exact Or.inr (Route.step r e ⟨hj,ht⟩)
  exact aux.resolve_right fun r => r.mem.2 hy

theorem alternate_of_separator {A B : Set X} (h : sideBySide S C A B)
    (he : boundary S C A = boundary S C B) (hn : ¬ clique S (boundary S C A)) :
    ∃ D u v, alternate S D u v := by
  unfold clique at hn
  push_neg at hn
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  have hx' := he ▸ hx
  have hy' := he ▸ hy
  obtain ⟨a,ha,hax⟩ := hx.2.2
  obtain ⟨b,hb,hby⟩ := hy.2.2
  obtain ⟨c,hc,hcx⟩ := hx'.2.2
  obtain ⟨d,hd,hdy⟩ := hy'.2.2
  obtain ⟨_,_,_,_,hA,hB,hdis⟩ := h
  obtain ⟨w,hw,hxw,r⟩ := (hA b hb a ha).first hax.flip
  let A' := {k | k ∈ A ∧ (k = w ∨ ¬ touch S x k)}
  let D := {k | k ∈ A' ∨ k ∈ B ∨ k = x ∨ k = y}
  have xD : x ∈ D := Or.inr (Or.inr (Or.inl rfl))
  have yD : y ∈ D := Or.inr (Or.inr (Or.inr rfl))
  have ne : x ≠ w := fun e => hx.2.1 (e.symm ▸ hw)
  have nwb : w ∉ B := by
    obtain ⟨i,_,hi⟩ := hxw
    exact fun h' => hdis w hw w h' ⟨i,hi,hi⟩
  let E := deleteEdge (touch S) x w
  refine ⟨D,x,w,xD,Or.inl ⟨hw,Or.inl rfl⟩,hxw,ne,?_,?_⟩
  · intro i hi hj k hk hk'
    rcases hk with ⟨_,rfl|he⟩|hk|rfl|rfl
    · exact Or.inr rfl
    · exact (he ⟨i,hi,hk'⟩).elim
    · exact (hdis w hw _ hk ⟨i,hj,hk'⟩).elim
    · exact Or.inl rfl
    · exact (hxy ⟨i,hi,hk'⟩).elim
  · have e₁ : Route E D x c := Route.step (Route.start xD)
      ⟨hcx.flip,fun k => nwb (k.2 ▸ hc),fun k => ne k.1⟩ (Or.inr (Or.inl hc))
    have e₂ : Route E D c d := (hB c hc d hd).change (fun _ k => Or.inr (Or.inl k))
      (fun i hi j hj e => ⟨e,fun k => nwb (k.2 ▸ hj),fun k => nwb (k.1 ▸ hi)⟩)
    have e₃ : Route E D d y := Route.step (Route.start (Or.inr (Or.inl hd)))
      ⟨hdy,fun k => hx'.2.1 (k.1 ▸ hd),fun k => nwb (k.1 ▸ hd)⟩ yD
    have e₄ : Route E D y b := Route.step (Route.start yD)
      ⟨hby.flip,fun k => hxy (k.1.symm ▸ (show touch S x x from by obtain ⟨i,hi,_⟩ := hxw; exact ⟨i,hi,hi⟩)),
        fun k => hx.2.1 (k.2 ▸ hb)⟩ (Or.inl (show b ∈ A' from r.turn.mem))
    have e₅ : Route E D b w := r.change (fun _ k => Or.inl k)
      (fun i hi j hj e => ⟨e,fun k => hx.2.1 (k.1 ▸ hi.1),fun k => hx.2.1 (k.2 ▸ hj.1)⟩)
    exact (((e₁.concat e₂).concat e₃).concat e₄).concat e₅

variable [Fintype X] [Fintype Z] [Nonempty Z]

theorem alternate_of_conformal (h : ¬ ∃ E, Join S E Set.univ) (hc : conformal S) :
    ∃ D u v, alternate S D u v := by
  obtain ⟨A,ha,hn⟩ := bad_simplicial h hc
  let P := fun n : ℕ => ∃ C D : Set X, clique S D ∧ D ⊆ C ∧ C \ D ≠ ∅ ∧
    (∀ x ∈ C \ D, ¬ simplicial S C x) ∧ C.ncard = n
  have ex : ∃ n, P n := ⟨_,A,∅,fun _ hx => hx.elim,Set.empty_subset _,
    by simpa using ha.ne_empty,fun x hx => hn _ hx.1,rfl⟩
  obtain ⟨C,D,hD,hd,he,hx,eq⟩ := Nat.find_spec ex
  rcases simplicial_shrink hD hd he hx with k|⟨C',D',lt,hD',hd',he',hx'⟩
  · obtain ⟨L,R,hs,e,hn⟩ := k
    exact alternate_of_separator hs e hn
  · exact (not_le.mpr ((Set.ncard_lt_ncard lt).trans_eq eq)
      (Nat.find_min' ex (m := C'.ncard) ⟨C',D',hD',hd',he',hx',rfl⟩)).elim

end Info.Tables
