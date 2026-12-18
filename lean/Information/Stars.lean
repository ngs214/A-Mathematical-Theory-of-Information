import Information.ExtendTree
noncomputable section
open scoped Classical
namespace Info.Rank
open Tables
variable {X Y : Type} {S : Y → Set X} {c : X → Y}
def Spoke (S : Y → Set X) (c : X → Y) (i j : Y) :=
  ∃ x, x ∈ S i ∧ x ∈ S j ∧ i ≠ j ∧ j = c x
def Stars (S : Y → Set X) (c : X → Y) (i j : Y) :=
  Spoke S c i j ∨ Spoke S c j i

lemma stars_sym : ∀ a b, Stars S c a b → Stars S c b a := fun _ _ => Or.symm

lemma forest_inter (hf : gForest S) {i j : Y} (ne : i ≠ j) : (S i ∩ S j).Subsingleton := by
  obtain ⟨g,hg,e⟩ := hf i
  intro a ha b hb
  exact (hg _ ha.1).symm.trans ((e j ne _ ha.2 _ hb.2).trans (hg _ hb.1))

theorem stars_acyclic (hf : gForest S) (c : X → Y) : Acyclic (Stars S c) := by
  have aux : ∀ i j, Spoke S c i j → ∃ P, Cut (Stars S c) Set.univ P i j := by
    rintro i j ⟨x,hi,hj,ne,cx⟩
    obtain ⟨g,hg,he⟩ := hf i
    let P := {a | a = i ∨ ∃ u ∈ S a, g u ≠ x}
    have out : ∀ a, a ∉ P ↔ a ≠ i ∧ ∀ u ∈ S a, g u = x := by
      intro a
      simp [P]
    refine ⟨P,Or.inl rfl,(out j).mpr ⟨Ne.symm ne,fun u hu =>
      (he _ ne _ hu x hj).trans (hg x hi)⟩,?_⟩
    intro a _ b _ e ha hb
    obtain ⟨bn,eq⟩ := (out b).mp hb
    have both : ∀ u ∈ S a, u ∈ S b → a = i ∧ u = x := by
      intro u hu hv
      have ai : a = i := by
        by_contra an
        exact (out a).mpr ⟨an,fun v h => (he _ (Ne.symm an) v h u hu).trans (eq _ hv)⟩ ha
      exact ⟨ai,(hg u (ai ▸ hu)).symm.trans (eq _ hv)⟩
    rcases e with ⟨u,hu,hv,_,cu⟩|⟨u,hv,hu,_,cu⟩
    · obtain ⟨ai,ux⟩ := both _ hu hv
      exact ⟨ai,cu.trans ((congrArg c ux).trans cx.symm)⟩
    obtain ⟨ai,ux⟩ := both _ hu hv
    exact (ne (ai.symm.trans (cu.trans ((congrArg c ux).trans cx.symm)))).elim
  refine ⟨stars_sym,?_⟩
  rintro a b (e|e)
  · exact aux a b e
  obtain ⟨P,hp⟩ := aux b a e
  exact ⟨Pᶜ,hp.flip stars_sym⟩

theorem stars_join [Fintype Y] [Nonempty Y] (hf : gForest S) (c : X → Y)
    (hc : ∀ x y, x ∈ S y → x ∈ S (c x)) :
    ∃ E, Extends (Stars S c) E ∧ Join S E Set.univ := by
  obtain ⟨E,he,ht⟩ := (stars_acyclic hf c).complete
  refine ⟨E,he,ht,?_⟩
  intro x i hi j hj
  have h : c x ∈ RowQuestions S Set.univ x := ⟨Set.mem_univ _,hc x i hi.2⟩
  have leg : Route E (RowQuestions S Set.univ x) i (c x) := by
    by_cases e : i = c x
    · rw [e];exact .start h
    exact .step (.start hi) (he _ _ (Or.inl ⟨x,hi.2,h.2,e,rfl⟩)) h
  by_cases e : j = c x
  · rw [e];exact leg
  exact .step leg (he _ _ (Or.inr ⟨x,hj.2,h.2,e,rfl⟩)) hj

theorem incidence_join [Fintype X] [Fintype Y] [Nonempty Y] (hf : ¬cycle S) :
    ∃ E, Join S E Set.univ := by
  let c := fun x => if h : ∃ y, x ∈ S y then h.choose else Classical.arbitrary Y
  have hc : ∀ x y, x ∈ S y → x ∈ S (c x) := by
    intro x y h
    have hy : ∃ z, x ∈ S z := ⟨y,h⟩
    simpa [c,hy] using hy.choose_spec
  obtain ⟨E,_,hj⟩ := stars_join ((forest_iff S).mpr hf) c hc
  exact ⟨E,hj⟩
end Info.Rank
