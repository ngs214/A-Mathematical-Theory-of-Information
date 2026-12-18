import Information.TablesRegular
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces
variable {X Z : Type} {S : Z → Set X} {d : ℕ} (H : RegularFaces S d)

abbrev Letter (d : ℕ) := ZMod d × ZMod 2
abbrev Text (X : Type) (d : ℕ) := X → Letter d

def charge (F : Finset X) : ZMod d := if F = H.hasFace.choose then 1 else 0

def valid (D : Set X) (t : Text X d) :=
  (∀ x ∉ D, t x = 0) ∧
  ∀ F ∈ H.faces, (F : Set X) ⊆ D → ∑ x ∈ F, (t x).1 = H.charge F

abbrev Answer (D : Set X) := {t : Text X d // H.valid D t}

theorem inside {F : Finset X} (hf : F ∈ H.faces) : (F : Set X) ⊆ H.core := by
  obtain ⟨i,e⟩ := H.occurs F hf
  exact e ▸ Set.inter_subset_left

theorem contains {F : Finset X} (hf : F ∈ H.faces) {i : Z} (hi : (F : Set X) ⊆ S i) :
    H.core ∩ S i = (F : Set X) := H.maximal F hf i (Set.subset_inter (H.inside hf) hi)

theorem unique {F G : Finset X} (hf : F ∈ H.faces) (hg : G ∈ H.faces) {i : Z}
    (hi : (F : Set X) ⊆ S i) (hj : (G : Set X) ⊆ S i) : F = G :=
  Finset.coe_injective ((H.contains hf hi).symm.trans (H.contains hg hj))

theorem extend {D : Set X} {i : Z} (h : D ⊆ S i) (s : H.Answer D) :
    ∃ t : H.Answer (S i), ∀ x ∈ D, t.val x = s.val x := by
  by_cases e : ∃ F ∈ H.faces, (F : Set X) ⊆ S i ∧ ¬ (F : Set X) ⊆ D
  · obtain ⟨F,hf,hi,hx⟩ := e
    obtain ⟨a,ha,hd⟩ := Set.not_subset.mp hx
    let b := H.charge F - ∑ x ∈ F, (s.val x).1
    let t := fun x => s.val x + if x = a then (b,(0 : ZMod 2)) else 0
    have ht : H.valid (S i) t := by
      constructor
      · intro x hx
        have hx' : x ≠ a := fun k => hx (k.symm ▸ hi ha)
        simp [t,hx',s.property.1 x (fun hD => hx (h hD))]
      intro G hg hG
      rw [H.unique hg hf hG hi]
      have he (x) : (t x).1 = (s.val x).1 + (if x = a then b else 0) := by
        by_cases k : x = a <;> simp [t,k]
      simp only [he,sum_add_distrib,sum_ite_eq',if_pos (show a ∈ F from ha),b]
      exact add_sub_cancel _ _
    exact ⟨⟨t,ht⟩,fun x hx => by
      have ne : x ≠ a := fun k => hd (k ▸ hx)
      simp [t,ne]⟩
  push_neg at e
  exact ⟨⟨s.val,fun x hx => s.property.1 x (fun hx' => hx (h hx')),
    fun F hf k => s.property.2 F hf (e F hf k)⟩,fun _ _ => rfl⟩

def report {D E : Set X} (h : D ⊆ E) (s : H.Answer E) : H.Answer D :=
  ⟨fun x => if x ∈ D then s.val x else 0,fun x hx => if_neg hx,fun F hf k => by
    exact (sum_congr rfl (fun x hx => by simp only [if_pos (k hx)])).trans (s.property.2 F hf (k.trans h))⟩

theorem onto {D : Set X} {i : Z} (h : D ⊆ S i) : Function.Surjective (H.report h) := by
  intro s
  obtain ⟨t,he⟩ := H.extend h s
  refine ⟨t,Subtype.ext ?_⟩
  funext x
  by_cases hx : x ∈ D
  · simpa [report,hx] using he x hx
  simp [report,hx,s.property.1 x hx]

theorem small_valid {D : Set X} (k : ∀ F ∈ H.faces, ¬ (F : Set X) ⊆ D)
    (s : Text X d) : H.valid D s ↔ ∀ x ∉ D, s x = 0 :=
  ⟨And.left,fun h => ⟨h,fun F hf he => (k F hf he).elim⟩⟩

theorem no_one (x : X) (F : Finset X) (hf : F ∈ H.faces) : ¬ (F : Set X) ⊆ {x} := by
  intro h
  have k : F ⊆ {x} := fun _ hy => mem_singleton.mpr (h hy)
  have e := card_le_card k
  rw [H.size _ hf,card_singleton] at e
  exact not_le.mpr H.large e

theorem coord_onto {i : Z} {x : X} (hx : x ∈ S i) :
    Function.Surjective (fun t : H.Answer (S i) => t.val x) := by
  intro u
  let s := fun y => if y = x then u else 0
  have hs : H.valid {x} s := (H.small_valid (H.no_one x) _).mpr (fun _ h => if_neg h)
  obtain ⟨t,ht⟩ := H.extend (Set.singleton_subset_iff.mpr hx) ⟨s,hs⟩
  exact ⟨t,(ht x rfl).trans (if_pos rfl)⟩

theorem inhabited (i : Z) : Nonempty (H.Answer (S i)) := by
  have h : H.valid ∅ (0 : Text X d) := by
    apply (H.small_valid _ _).mpr (fun _ _ => rfl)
    intro F hf k
    have h0 : F = ∅ := Finset.coe_injective (by rw [Finset.coe_empty]; exact Set.eq_empty_of_subset_empty k)
    have hs := H.size F hf
    rw [h0,card_empty] at hs
    have := H.large
    omega
  obtain ⟨t,_⟩ := H.extend (Set.empty_subset (S i)) ⟨_,h⟩
  exact ⟨t⟩

end Info.Tables.RegularFaces
