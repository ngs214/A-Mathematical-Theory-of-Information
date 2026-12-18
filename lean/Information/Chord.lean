import Information.TablesObstruct
import Information.Incidence
noncomputable section
open scoped Classical
namespace Info.Tables
variable {X Z : Type} {E : X → X → Prop} {L C D : Set X} {x y z : X}

def depsOf (E : X → X → Prop) (C : Set X) (x : X) := {y ∈ C | y ≠ x ∧ E x y}

def triFree (E : X → X → Prop) (C : Set X) :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → b ≠ c → a ≠ c → E a b → E a c → E b c → False

lemma one_next (r : Route E L x y) (hn : x ≠ y) :
    ∃ z ∈ L, z ≠ x ∧ E x z ∧
    Route E {v ∈ L | v ≠ x ∧ (v = z ∨ ¬ E x v)} z y := by
  rcases last_exit r (B:={x}) rfl with e|⟨a,_,b,hb,ha,hbx,he,p⟩
  · exact (hn (Eq.symm e)).elim
  have ax : a = x := ha
  subst a
  rcases last_exit p (B:={v | E x v}) he with hy|⟨i,hi,j,hj,hxi,hxj,e,q⟩
  · exact ⟨y,r.mem,Ne.symm hn,hy,.start ⟨r.mem,Ne.symm hn,Or.inl rfl⟩⟩
  exact ⟨i,hi.1,hi.2,hxi,Rank.append_route
    (.step (.start ⟨hi.1,hi.2,Or.inl rfl⟩) e ⟨hj.1,hj.2,Or.inr hxj⟩)
    (q.weaken (fun _ h => ⟨h.1.1,h.1.2,Or.inr h.2⟩))⟩

lemma tri_add (hs : ∀ a b, E a b → E b a) (ht : triFree E C)
    (one : ∀ w ∈ C, E x w → w = z) : triFree E (insert x C) := by
  rintro a (rfl|ha) b (rfl|hb) c (rfl|hc) ab bc ac e f g
  all_goals first
    | exact (ab rfl).elim
    | exact (bc rfl).elim
    | exact (ac rfl).elim
    | exact bc ((one _ hb e).trans (one _ hc f).symm)
    | exact ac ((one _ ha (hs _ _ e)).trans (one _ hc g).symm)
    | exact ab ((one _ ha (hs _ _ f)).trans (one _ hb (hs _ _ g)).symm)
    | exact ht _ ha _ hb _ hc ab bc ac e f g

lemma induced_path [Finite X] (hs : ∀ a b, E a b → E b a) (r : Route E L x y) :
    ∃ C ⊆ L, x ∈ C ∧ y ∈ C ∧ (∀ w ∈ C, Route E C x w) ∧ triFree E C ∧
      ∀ w ∈ C, (depsOf E C w).ncard + (if w=x then 1 else 0) + (if w=y then 1 else 0) = 2 := by
  induction en : L.ncard using Nat.strong_induction_on generalizing L x with
  | h n ih =>
    by_cases h : x = y
    · subst y
      refine ⟨{x},Set.singleton_subset_iff.mpr r.mem,rfl,rfl,?_,?_,?_⟩
      · rintro _ rfl; exact .start rfl
      · rintro _ rfl _ rfl _ rfl ne;exact (ne rfl).elim
      rintro w rfl
      have he : depsOf E {w} w = ∅ := Set.Subset.antisymm (fun _ k => (k.2.1 k.1).elim) (Set.empty_subset _)
      simp [he]
    obtain ⟨z,hz,zx,e,q⟩ := one_next r h
    let D := {v ∈ L | v ≠ x ∧ (v = z ∨ ¬ E x v)}
    have lt : D.ncard < n := by
      rw [← en]
      exact Set.ncard_lt_ncard ⟨fun _ t => t.1,fun k => (k (Rank.start_mem r)).2.1 rfl⟩
    obtain ⟨C,hd,hz',hy,conn,tri,deg⟩ := ih _ lt q rfl
    have hx : x ∉ C := fun k => (hd k).2.1 rfl
    have one : ∀ w ∈ C, E x w → w = z := fun w hw he => (hd hw).2.2.resolve_right (not_not.mpr he)
    refine ⟨insert x C,Set.insert_subset (Rank.start_mem r) (fun _ k => (hd k).1),
      Set.mem_insert _ _,Set.mem_insert_of_mem _ hy,?_,tri_add hs tri one,?_⟩
    · rintro w (rfl|hw)
      · exact .start (Set.mem_insert _ _)
      exact Rank.append_route (.step (.start (Set.mem_insert _ _)) e (Set.mem_insert_of_mem _ hz'))
        ((conn w hw).weaken (Set.subset_insert _ _))
    rintro w hw
    by_cases wx : w = x
    · subst w
      have eq : depsOf E (insert x C) x = {z} := by
        ext v
        exact ⟨fun k => one _ (k.1.resolve_left k.2.1) k.2.2,by
          rintro rfl;exact ⟨Set.mem_insert_of_mem _ hz',zx,e⟩⟩
      simp [eq,h]
    have hw' : w ∈ C := hw.resolve_left wx
    have hh := deg w hw'
    by_cases wz : w = z
    · subst w
      have eq : depsOf E (insert x C) z = insert x (depsOf E C z) := by
        ext v
        constructor
        · rintro ⟨hv,ne,f⟩
          exact hv.imp_right fun t => ⟨t,ne,f⟩
        rintro (rfl|⟨hv,ne,f⟩)
        · exact ⟨Set.mem_insert _ _,Ne.symm zx,hs _ _ e⟩
        exact ⟨Set.mem_insert_of_mem _ hv,ne,f⟩
      rw [eq,Set.ncard_insert_of_not_mem (fun k => hx k.1)]
      simpa [zx] using hh
    have eq : depsOf E (insert x C) w = depsOf E C w := by
      ext v
      constructor
      · rintro ⟨hv,ne,f⟩
        exact ⟨hv.resolve_left (by rintro rfl;exact wz (one _ hw' (hs _ _ f))),ne,f⟩
      exact fun k => ⟨Set.mem_insert_of_mem _ k.1,k.2⟩
    rw [eq]; simpa [wx,wz] using hh
end Info.Tables
