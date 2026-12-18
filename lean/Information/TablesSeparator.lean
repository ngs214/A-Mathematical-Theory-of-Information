import Information.TablesCore

noncomputable section
open scoped Classical
namespace Info.Tables

variable {X Z : Type} {S : Z → Set X} {A B C : Set X} {x y : X}

theorem Route.concat {E : X → X → Prop} {z : X}
    (h : Route E A x y) (k : Route E A y z) : Route E A x z := by
  induction k with
  | start => exact h
  | step _ e hz ih => exact Route.step ih e hz

theorem Route.turn (h : Route (touch S) A x y) : Route (touch S) A y x := by
  induction h with
  | start h => exact Route.start h
  | step r e hz ih => exact (Route.step (Route.start hz) e.flip r.mem).concat ih

theorem enlarge (h : Connected (touch S) A) (hx : x ∈ A) (he : touch S x y) :
    Connected (touch S) (insert y A) := by
  have k : ∀ z ∈ insert y A, Route (touch S) (insert y A) x z := by
    intro z hz
    rcases hz with rfl|hz
    · exact Route.step (Route.start (Set.mem_insert_of_mem _ hx)) he (Set.mem_insert _ _)
    · exact (h x hx z hz).weaken (Set.subset_insert _ _)
  intro u hu v hv
  exact (k u hu).turn.concat (k v hv)

def sideBySide (S : Z → Set X) (C A B : Set X) :=
  A.Nonempty ∧ B.Nonempty ∧ A ⊆ C ∧ B ⊆ C ∧ Connected (touch S) A ∧
    Connected (touch S) B ∧ ∀ i ∈ A, ∀ j ∈ B, ¬ touch S i j

def boundary (S : Z → Set X) (C A : Set X) :=
  {x | x ∈ C ∧ x ∉ A ∧ ∃ y ∈ A, touch S y x}

theorem sideBySide.flip (h : sideBySide S C A B) : sideBySide S C B A := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact ⟨h₂,h₁,h₄,h₃,h₆,h₅,fun _ hj _ hi e => h₇ _ hi _ hj e.flip⟩

theorem singleton_connected (S : Z → Set X) (x : X) : Connected (touch S) {x} := by
  rintro _ rfl _ rfl
  exact Route.start rfl

variable [Fintype X]

theorem separate (hn : ¬ clique S C) :
    ∃ A B, sideBySide S C A B ∧ boundary S C A = boundary S C B := by
  unfold clique at hn
  push_neg at hn
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  let P := fun n : ℕ => ∃ A B, sideBySide S C A B ∧ A.ncard + B.ncard = n
  have hP : ∃ n, P n := by
    refine ⟨_,{x},{y},⟨⟨x,rfl⟩,⟨y,rfl⟩,Set.singleton_subset_iff.mpr hx,
      Set.singleton_subset_iff.mpr hy,singleton_connected _ _,singleton_connected _ _,?_⟩,rfl⟩
    rintro _ rfl _ rfl
    exact hxy
  have hb : ∃ n, ∀ m, P m → m ≤ n := by
    refine ⟨C.ncard + C.ncard,?_⟩
    rintro _ ⟨A,B,h,rfl⟩
    exact Nat.add_le_add (Set.ncard_le_ncard h.2.2.1) (Set.ncard_le_ncard h.2.2.2.1)
  obtain ⟨A,B,h,he⟩ := Nat.findGreatest_spec (P := P) (n := hb.choose)
    (hb.choose_spec hP.choose hP.choose_spec) hP.choose_spec
  have claim : ∀ {D F}, sideBySide S C D F → D.ncard + F.ncard =
      Nat.findGreatest P hb.choose → boundary S C D ⊆ boundary S C F := by
    rintro D F ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ hsum a ⟨ha,had,i,hi,hia⟩
    refine ⟨ha,fun hf => h₇ i hi a hf hia,?_⟩
    by_contra! he
    have hD : sideBySide S C (insert a D) F := by
      refine ⟨⟨a,Set.mem_insert _ _⟩,h₂,Set.insert_subset ha h₃,h₄,enlarge h₅ hi hia,h₆,?_⟩
      rintro k (rfl|hk) j hj he'
      · exact he j hj he'.flip
      · exact h₇ k hk j hj he'
    have hp : P ((insert a D).ncard + F.ncard) := ⟨_,_,hD,rfl⟩
    have hl := Nat.le_findGreatest (hb.choose_spec _ hp) hp
    rw [Set.ncard_insert_of_not_mem had] at hl
    omega
  exact ⟨A,B,h,Set.Subset.antisymm (claim h he) (claim h.flip ((Nat.add_comm _ _).trans he))⟩

theorem simplicial_shrink {D : Set X} (hD : clique S D) (_hd : D ⊆ C) (he : C \ D ≠ ∅)
    (hn : ∀ x ∈ C \ D, ¬ simplicial S C x) :
    (∃ A B, sideBySide S C A B ∧ boundary S C A = boundary S C B ∧ ¬ clique S (boundary S C A)) ∨
    ∃ C' D', C' ⊂ C ∧ clique S D' ∧ D' ⊆ C' ∧ C' \ D' ≠ ∅ ∧ ∀ x ∈ C' \ D', ¬ simplicial S C' x := by
  have hc : ¬ clique S C := by
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    intro k
    exact hn x hx (fun _ a _ b => k _ a.1 _ b.1)
  obtain ⟨A,B,h,eq⟩ := separate hc
  by_cases k : clique S (boundary S C A)
  · right
    have step : ∀ {L R}, sideBySide S C L R → clique S (boundary S C L) →
        (∀ x ∈ L, x ∉ D) →
        ∃ C' D', C' ⊂ C ∧ clique S D' ∧ D' ⊆ C' ∧ C' \ D' ≠ ∅ ∧
          ∀ x ∈ C' \ D', ¬ simplicial S C' x := by
      rintro L R ⟨⟨l,hl⟩,⟨r,hr⟩,h₃,h₄,h₅,h₆,h₇⟩ hK h₈
      let M := boundary S C L
      refine ⟨L ∪ M,M,⟨Set.union_subset h₃ (fun _ hm => hm.1),?_⟩,hK,Set.subset_union_right,
        Set.nonempty_iff_ne_empty.mp ⟨l,Or.inl hl,fun hm => hm.2.1 hl⟩,?_⟩
      · intro sub
        rcases sub (h₄ hr) with h'|⟨_,_,i,hi,e⟩
        · have hs : touch S r r := by
            by_contra ne
            apply hn r ⟨h₄ hr,h₈ _ h'⟩
            rintro z ⟨_,j,hj,_⟩
            exact (ne ⟨j,hj,hj⟩).elim
          exact h₇ r h' r hr hs
        · exact h₇ i hi r hr e
      · intro x hx hs
        have hlx := hx.1.resolve_right hx.2
        apply hn x ⟨h₃ hlx,h₈ _ hlx⟩
        have ne : neighbors S C x ⊆ neighbors S (L ∪ M) x := by
          intro q hq
          refine ⟨?_,hq.2⟩
          by_cases e : q ∈ L
          · exact Or.inl e
          · exact Or.inr ⟨hq.1,e,x,hlx,hq.2⟩
        exact fun _ a _ b => hs _ (ne a) _ (ne b)
    by_cases l : ∀ x ∈ A, x ∉ D
    · exact step h k l
    · push_neg at l
      obtain ⟨x,hx,hxd⟩ := l
      exact step h.flip (eq ▸ k) (fun y hy hyd =>
        h.2.2.2.2.2.2 x hx y hy (hD x hxd y hyd))
  · exact Or.inl ⟨A,B,h,eq,k⟩

end Info.Tables
