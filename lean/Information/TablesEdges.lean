import Information.TablesTwice
noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Tables

theorem forced_edge {E : X → X → Prop} (h : Join S E Set.univ) (i j : X) (hne : i ≠ j) :
    E i j := by
  obtain ⟨x,hx⟩ := pair_overlap i j hne
  have hk : x ∈ S i ∩ S j := hx.symm ▸ (Set.mem_singleton x)
  have hi := (mem_S _ _).mp hk.1
  have hj := (mem_S _ _).mp hk.2
  by_contra hn
  have hj' := h.2 x i ⟨Set.mem_univ _,hk.1⟩ j ⟨Set.mem_univ _,hk.2⟩
  apply hne
  symm
  apply hj'.closed {i} (Set.mem_singleton i)
  intro u _ v hv he hu
  change u = i at hu
  change v = i
  have hv' := (mem_S _ _).mp hv.2
  have nv : v ≠ j := by rintro rfl; exact hn (hu ▸ he)
  unfold X at *
  omega

theorem neighbor {E : X → X → Prop} (t : Tree E Set.univ) (i j k : X)
    (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) : E i j ∨ E i k := by
  by_contra! hn
  have hk := t.connected i (Set.mem_univ _) j (Set.mem_univ _)
  apply h
  symm
  apply hk.closed {i} (Set.mem_singleton i)
  intro u _ v _ he hu
  change u = i at hu
  change v = i
  subst u
  obtain ⟨e,f⟩ := hn
  have nv : v ≠ j := by rintro rfl; contradiction
  have mv : v ≠ k := by rintro rfl; contradiction
  unfold X at *
  omega

theorem two_edges {E : X → X → Prop} (t : Tree E Set.univ) :
    (E 0 1 ∧ E 0 2 ∧ ¬ E 1 2) ∨ (E 0 1 ∧ ¬ E 0 2 ∧ E 1 2) ∨ (¬ E 0 1 ∧ E 0 2 ∧ E 1 2) := by
  have a := neighbor t 0 1 2 (by decide) (by decide) (by decide)
  have b : E 0 1 ∨ E 1 2 :=
    (neighbor t 1 0 2 (by decide) (by decide) (by decide)).imp_left (t.symmetric 1 0)
  have c : E 0 2 ∨ E 1 2 :=
    (neighbor t 2 0 1 (by decide) (by decide) (by decide)).imp (t.symmetric 2 0) (t.symmetric 2 1)
  have d : E 0 1 → E 0 2 → E 1 2 → False := by
    intro e f g
    apply t.bridge 0 (Set.mem_univ _) 1 (Set.mem_univ _) e
    exact ((Route.start (Set.mem_univ (0:X))).step ⟨f,by decide⟩ (Set.mem_univ (2:X))).step
      ⟨t.symmetric _ _ g,by decide⟩ (Set.mem_univ _)
  tauto

end Info.Triangle
