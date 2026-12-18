import Information.TablesTree
noncomputable section
open scoped Classical
namespace Info.Tables

variable {X Z : Type} {E : Z → Z → Prop} {L P : Set Z} {u v : Z}
variable {S : Z → Set X}

variable [Fintype X] [Fintype Z] {Y : Z → Type} [∀ z, Fintype (Y z)]
variable {W : Family X Y}

def SupportsOn (S : Z → Set X) (W : Family X Y) (L : Set Z) :=
  ∃ (U : Type) (_ : Fintype U) (K : Channel X U), ∀ z ∈ L, Equivalent (S z) K (W z)

def EdgeTests (S : Z → Set X) (W : Family X Y) (E : Z → Z → Prop) :=
  ∀ i j, E i j → Equivalent (S i ∩ S j) (W i) (W j)

omit [Fintype X] [Fintype Z] in
theorem in_cover (hu : u ∈ L) : S u ⊆ cover S L := fun _ hx => ⟨u,hu,hx⟩

omit [Fintype Z] in
theorem merge (hu : u ∈ L) (hv : v ∈ L) (hc : Cut E L P u v)
    (hS : cover S (L ∩ P) ∩ cover S (L ∩ Pᶜ) = S u ∩ S v)
    (ht : Equivalent (S u ∩ S v) (W u) (W v))
    (hL : SupportsOn S W (L ∩ P)) (hR : SupportsOn S W (L ∩ Pᶜ)) :
    SupportsOn S W L := by
  obtain ⟨U,instU,K,hK⟩ := hL
  obtain ⟨V,instV,H,hH⟩ := hR
  have h : Equivalent (cover S (L ∩ P) ∩ cover S (L ∩ Pᶜ)) K H := by
    rw [hS]
    exact ((hK u ⟨hu,hc.1⟩).mono Set.inter_subset_left).trans
      (ht.trans ((hH v ⟨hv,hc.2.1⟩).symm.mono Set.inter_subset_right))
  obtain ⟨T,hTL,hTR⟩ := paste h
  refine ⟨U × V,inferInstance,T,fun z hz => ?_⟩
  by_cases hp : z ∈ P
  · exact (hTL.mono (in_cover ⟨hz,hp⟩)).trans (hK z ⟨hz,hp⟩)
  · exact (hTR.mono (in_cover ⟨hz,hp⟩)).trans (hH z ⟨hz,hp⟩)

theorem inductive_compatibility (h : Join S E L) (ht : EdgeTests S W E) :
    SupportsOn S W L := by
  suffices ∀ n, ∀ J : Set Z, J.ncard = n → Join S E J → SupportsOn S W J from this _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hn hj
    by_cases he : J.Subsingleton
    · obtain ⟨u,hu⟩ := hj.1.nonempty
      refine ⟨Y u,inferInstance,W u,fun v hv => ?_⟩
      rw [he hv hu]
      exact Equivalent.refl _ _
    obtain ⟨i,hi,j,hj',e⟩ := hj.1.edge he
    obtain ⟨P,hP⟩ := tree_cut hj.1 hi hj' e
    have hl : (J ∩ P).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun sub => hP.2.1 (sub hj').2⟩
    have hr : (J ∩ Pᶜ).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun sub => (sub hi).2 hP.1⟩
    exact merge hi hj' hP (hj.cut hi hj' hP) (ht _ _ e)
      (ih _ hl _ rfl (hj.side hi hP)) (ih _ hr _ rfl (hj.side hj' (hP.flip hj.1.symmetric)))

/-- The edge tests suffice on every join tree. The domain is the actual set of
questions. Repeated supports, empty intersections and unequal alphabets are allowed. -/
theorem join_compatibility (h : Join S E Set.univ) :
    Admits S W ↔ EdgeTests S W E := by
  constructor
  · exact fun ha i j _ => overlap ha i j
  · intro ht
    obtain ⟨U,inst,K,hK⟩ := inductive_compatibility h ht
    exact ⟨U,inst,K,fun z => hK z (Set.mem_univ _)⟩

theorem all_tests (h : Join S E Set.univ)
    (ht : ∀ i j, Equivalent (S i ∩ S j) (W i) (W j)) : Admits S W :=
  (join_compatibility h).mpr (fun i j _ => ht i j)

end Info.Tables
