import Information.Chord
noncomputable section
open scoped Classical
namespace Info.Tables
variable {Y : Type} {E F : Y → Y → Prop} {x y : Y}

def Extends (E F : Y → Y → Prop) := ∀ a b, E a b → F a b

structure Acyclic (E : Y → Y → Prop) : Prop where
  symm : ∀ a b, E a b → E b a
  cut : ∀ a b, E a b → ∃ P, Cut E Set.univ P a b

theorem Acyclic.tree [Nonempty Y] (h : Acyclic E) (hc : Connected E Set.univ) :
    Tree E Set.univ := by
  refine ⟨Set.univ_nonempty,h.symm,hc,?_⟩
  intro a ha b hb he r
  obtain ⟨P,u,v,g⟩ := h.cut a b he
  exact v (r.closed P u (fun i hi j hj e iP =>
    Classical.byContradiction fun jP => e.2.1 (g i hi j hj e.1 iP jP)))

def attachEdge (E : Y → Y → Prop) (x y a b : Y) :=
  E a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)

lemma Acyclic.extend (h : Acyclic E) (k : ¬ Route E Set.univ x y) : Acyclic (attachEdge E x y) := by
  let R := {z | Route E Set.univ x z}
  have xr : x ∈ R := Route.start (Set.mem_univ _)
  have yr : y ∉ R := k
  have eq : ∀ a b, E a b → (a ∈ R ↔ b ∈ R) := fun a b e =>
    ⟨fun r => Route.step r e (Set.mem_univ _),fun r => Route.step r (h.symm _ _ e) (Set.mem_univ _)⟩
  have sym : ∀ a b, attachEdge E x y a b → attachEdge E x y b a := by
    rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (h.symm _ _ e)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have cr : Cut (attachEdge E x y) Set.univ R x y := by
    refine ⟨xr,yr,?_⟩
    rintro a _ b _ (e|g|⟨rfl,rfl⟩) ha hb
    · exact (hb ((eq _ _ e).mp ha)).elim
    · exact g
    exact (yr ha).elim
  refine ⟨sym,?_⟩
  rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · obtain ⟨P,pa,pb,c⟩ := h.cut a b e
    let T := {u | (u ∈ R ↔ a ∈ R)}
    let w := if a ∈ R then x else y
    let Q := {u | if u ∈ T then u ∈ P else w ∈ P}
    have ht : a ∈ T := Iff.rfl
    have hb : b ∈ T := (eq _ _ e).symm
    have same : x ∈ Q ↔ y ∈ Q := by
      by_cases ha : a ∈ R <;> simp [Q,T,w,ha,xr,yr]
    refine ⟨Q,by simp [Q,ht,pa],by simp [Q,hb,pb],?_⟩
    rintro i hi j hj (g|⟨rfl,rfl⟩|⟨rfl,rfl⟩) u v
    · by_cases hi' : i ∈ T
      · have hj' : j ∈ T := (eq _ _ g).symm.trans hi'
        exact c i hi j hj g (by simpa [Q,hi'] using u) (by simpa [Q,hj'] using v)
      have hj' : j ∉ T := fun t => hi' ((eq _ _ g).trans t)
      simp [Q,hi'] at u
      simp [Q,hj',u] at v
    · exact (v (same.mp u)).elim
    exact (v (same.mpr u)).elim
  · exact ⟨R,cr⟩
  exact ⟨Rᶜ,cr.flip sym⟩

theorem Acyclic.complete [Fintype Y] [Nonempty Y] (h : Acyclic E) :
    ∃ F, Extends E F ∧ Tree F Set.univ := by
  let D (F : Y → Y → Prop) := {p : Y × Y | F p.1 p.2}
  let s := Finset.univ.filter fun F : Y → Y → Prop => Extends E F ∧ Acyclic F
  have hn : s.Nonempty := ⟨E,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => id,h⟩⟩
  obtain ⟨F,hf,mx⟩ := Finset.exists_max_image s (fun F => (D F).ncard) hn
  obtain ⟨_,he,hc⟩ := Finset.mem_filter.mp hf
  refine ⟨F,he,hc.tree ?_⟩
  intro x hx y hy
  by_contra k
  have hg : attachEdge F x y ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i j g => Or.inl (he i j g),hc.extend k⟩
  apply (not_lt.mpr (mx _ hg))
  refine Set.ncard_lt_ncard ?_
  refine ⟨fun _ t => Or.inl t,fun sub => k (.step (.start hx) ?_ hy)⟩
  exact sub (show (x,y) ∈ D (attachEdge F x y) from Or.inr (Or.inl ⟨rfl,rfl⟩))
end Info.Tables
