import Information.RankForest
import Information.TablesCut
noncomputable section
open scoped Classical
namespace Info.Rank
open Tables
variable {X Y V : Type} {E : V → V → Prop} {L : Set V} {u v w : V}

inductive SimplePath (E : V → V → Prop) : Set V → V → V → Prop
  | stop {L u} (hu : u ∈ L) : SimplePath E L u u
  | next {L u v w} (hu : u ∈ L) (he : E u v) (h : SimplePath E (L \ {u}) v w) :
      SimplePath E L u w

theorem append_route (p : Route E L u v) (q : Route E L v w) : Route E L u w := by
  induction q with
  | start => exact p
  | step _ he h ih => exact Route.step ih he h

theorem start_mem (p : Route E L u v) : u ∈ L := by
  induction p with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem simple_route [Finite V] : SimplePath E L u v ↔ Route E L u v := by
  constructor
  · intro p
    induction p with
    | stop h => exact .start h
    | next hu he _ ih =>
      exact append_route (.step (.start hu) he (start_mem ih).1) (ih.weaken Set.diff_subset)
  intro p
  induction n : L.ncard using Nat.strong_induction_on generalizing L u with
  | h n ih =>
    rcases last_exit p (B:={u}) rfl with hv|⟨a,ha,b,hb,ha',_,he,q⟩
    · obtain rfl : v = u := hv
      exact .stop (start_mem p)
    obtain rfl : a = u := ha'
    exact .next ha he (ih _ ((Set.ncard_lt_ncard (Set.diff_singleton_ssubset.mpr ha)).trans_eq n) q rfl)

def incidence (S : Y → Set X) : X ⊕ Y → X ⊕ Y → Prop
  | .inl i, .inr y => i ∈ S y
  | .inr y, .inl i => i ∈ S y
  | _, _ => False

def deleted (X : Type) (y : Y) := ({Sum.inr y} : Set (X ⊕ Y))ᶜ

/-- A cycle starts at output y, goes to i, follows a vertex-simple path avoiding y,
    and returns to y from a different state j. -/
def cycle (S : Y → Set X) := ∃ y, ∃ i ∈ S y, ∃ j ∈ S y, i ≠ j ∧
  SimplePath (incidence S) (deleted X y) (.inl i) (.inl j)

theorem forest_iff [Finite X] [Finite Y] (S : Y → Set X) : gForest S ↔ ¬ cycle S := by
  constructor
  · rintro h ⟨y,i,hi,j,hj,ne,path⟩
    obtain ⟨g,hg,he⟩ := h y
    let P : Set (X ⊕ Y) := {v | match v with
      | .inl k => g k = i
      | .inr z => ∀ x ∈ S z, g x = i}
    have hc : Sum.inl j ∈ P := by
      apply (simple_route.mp path).closed P (hg i hi)
      rintro (a|z) ha (b|w) hb e h'
      · exact False.elim e
      · intro x hx
        have hn : y ≠ w := by rintro rfl;exact hb rfl
        exact (he w hn x hx a e).trans h'
      · exact (show ∀ x ∈ S z, g x = i from h') b e
      exact False.elim e
    exact ne ((show g j = i from hc).symm.trans (hg j hj))
  intro h y
  rcases isEmpty_or_nonempty X with hem|hem
  · exact ⟨id,fun _ _ => rfl,fun _ _ i => isEmptyElim i⟩
  let C (i : X) := {j ∈ S y | Route (incidence S) (deleted X y) (.inl i) (.inl j)}
  let pick (T : Set X) := if ht : T.Nonempty then ht.choose else Classical.arbitrary X
  have st (i : X) : Sum.inl i ∈ deleted X y := by simp [deleted]
  refine ⟨fun i => pick (C i),?_,?_⟩
  · intro i hi
    have hn : (C i).Nonempty := ⟨i,hi,Route.start (st i)⟩
    simp only [pick,dif_pos hn]
    by_contra he
    exact h ⟨y,i,hi,_,hn.choose_spec.1,Ne.symm he,simple_route.mpr hn.choose_spec.2⟩
  intro z hz i hi j hj
  have hz' : Sum.inr z ∈ deleted X y := by simp [deleted,Ne.symm hz]
  have sub (a b : X) (ha : a ∈ S z) (hb : b ∈ S z) : C a ⊆ C b := by
    intro k hk
    exact ⟨hk.1,append_route (.step (j:=Sum.inl a) (.step (j:=Sum.inr z) (.start (st b)) hb hz') ha (st a)) hk.2⟩
  exact congrArg pick (Set.Subset.antisymm (sub i j hi hj) (sub j i hj hi))
end Info.Rank
