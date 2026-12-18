import Information.TablesRegular
import Information.Faces
noncomputable section
open Finset
open scoped Classical
namespace Info.Tables
variable {X Z : Type} [Fintype X] {S : Z → Set X} {C : Set X}

theorem ncard_fin (C : Set X) : C.toFinset.card = C.ncard := by
  rw [Set.ncard_eq_toFinset_card,Set.toFinite_toFinset]

theorem polygon_regular (h : Polygon S C) : Nonempty (RegularFaces S 2) := by
  obtain ⟨hC,hconn,deg,pair⟩ := h
  let L := univ.filter fun F : Finset X => ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ touch S x y ∧ F = {x,y}
  have exact_deg (x : X) (hx : x ∈ C) : (L.filter (fun F => x ∈ F)).card = 2 := by
    let T := (depsOf (touch S) C x).toFinset
    have eq : L.filter (fun F => x ∈ F) = T.image (fun y => {x,y}) := by
      ext F
      constructor
      · intro hf
        obtain ⟨hf,hm⟩ := mem_filter.mp hf
        obtain ⟨a,ha,b,hb,ne,t,rfl⟩ := (mem_filter.mp hf).2
        rcases mem_insert.mp hm with rfl|h'
        · exact mem_image.mpr ⟨b,Set.mem_toFinset.mpr ⟨hb,Ne.symm ne,t⟩,rfl⟩
        have ex := mem_singleton.mp h'
        subst b
        exact mem_image.mpr ⟨a,Set.mem_toFinset.mpr ⟨ha,ne,t.flip⟩,pair_comm _ _⟩
      intro hf
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
      obtain ⟨hc,ne,t⟩ := Set.mem_toFinset.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,hx,y,hc,Ne.symm ne,t,rfl⟩,
        mem_insert_self _ _⟩
    rw [eq,card_image_of_injOn,show T.card = 2 by unfold T;rw [ncard_fin,deg _ hx]]
    intro a ha b hb he
    change ({x,a} : Finset X) = {x,b} at he
    have k : a ∈ ({x,b} : Finset X) := he ▸ (show a ∈ ({x,a} : Finset X) by simp)
    exact mem_singleton.mp ((mem_insert.mp k).resolve_left (Set.mem_toFinset.mp ha).2.1)
  obtain ⟨v,hv⟩ := hC
  have hn := (card_pos.mp (show 0 < (L.filter (fun F => v ∈ F)).card by rw [exact_deg _ hv];decide))
  refine ⟨⟨C,L,hn.mono (filter_subset _ _),le_rfl,hconn,?_,exact_deg,?_,?_⟩⟩
  · intro F hf
    obtain ⟨x,hx,y,hy,ne,t,rfl⟩ := (mem_filter.mp hf).2
    simp [ne]
  · intro F hf
    obtain ⟨x,hx,y,hy,ne,⟨i,hi,hj⟩,rfl⟩ := (mem_filter.mp hf).2
    exact ⟨i,by simpa using pair i x ⟨hx,hi⟩ y ⟨hy,hj⟩ ne⟩
  intro F hf i h
  obtain ⟨x,hx,y,hy,ne,t,rfl⟩ := (mem_filter.mp hf).2
  simpa using pair i x (h (by simp)) y (h (by simp)) ne

theorem simplex_regular (hc : 3 ≤ C.ncard) (hn : ∀ i, ¬ C ⊆ S i)
    (he : ∀ x ∈ C, ∃ i, C ∩ S i = C \ {x}) : Nonempty (RegularFaces S (C.ncard-1)) := by
  let T := C.toFinset
  let L := T.image (fun x => T.erase x)
  have ct : T.card = C.ncard := ncard_fin C
  have ex : T.Nonempty := card_pos.mp (by omega)
  have as_set (x : X) : ((T.erase x : Finset X) : Set X) = C \ {x} := by
    ext w
    simp [T,and_comm]
  refine ⟨⟨C,L,ex.image _,by omega,?_,?_,?_,?_,?_⟩⟩
  · intro x hx y hy
    obtain ⟨z,hz,zx⟩ := exists_mem_ne (show 1 < (T.erase x).card by
      rw [card_erase_of_mem (show x ∈ T from Set.mem_toFinset.mpr hx)];omega) y
    obtain ⟨nz,zt⟩ := mem_erase.mp hz
    obtain ⟨i,hi⟩ := he z (Set.mem_toFinset.mp zt)
    have q : x ∈ C ∩ S i := hi.symm ▸ (show x ∈ C \ {z} from ⟨hx,Ne.symm nz⟩)
    have r : y ∈ C ∩ S i := hi.symm ▸ (show y ∈ C \ {z} from ⟨hy,Ne.symm zx⟩)
    exact .step (.start hx) ⟨i,q.2,r.2⟩ hy
  · intro F hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    rw [card_erase_of_mem hz,ct]
  · intro x hx
    have xt : x ∈ T := Set.mem_toFinset.mpr hx
    have eq : L.filter (fun F => x ∈ F) = (T.erase x).image (fun y => T.erase y) := by
      ext F
      constructor
      · intro hf
        obtain ⟨hl,hf⟩ := mem_filter.mp hf
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
        exact mem_image.mpr ⟨z,mem_erase.mpr ⟨Ne.symm (mem_erase.mp hf).1,hz⟩,rfl⟩
      intro hf
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_erase.mp hz).2,
        mem_erase.mpr ⟨Ne.symm (mem_erase.mp hz).1,xt⟩⟩
    rw [eq,card_image_of_injOn,card_erase_of_mem xt,ct]
    intro a ha b hb e
    by_contra ne
    have k : a ∈ T.erase b := mem_erase.mpr ⟨ne,(mem_erase.mp ha).2⟩
    change T.erase a = T.erase b at e
    rw [← e] at k
    exact (mem_erase.mp k).1 rfl
  · intro F hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    rw [as_set]
    exact he z (Set.mem_toFinset.mp hz)
  intro F hf i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
  rw [as_set] at hi ⊢
  refine Set.Subset.antisymm ?_ hi
  intro x hx
  refine ⟨hx.1,fun eq => hn i (fun w hw => ?_)⟩
  by_cases e : w = z
  · exact (show x = z from eq).trans e.symm ▸ hx.2
  exact (hi ⟨hw,e⟩).2

theorem regular_of_no_join [Fintype Z] [Nonempty Z] (h : ¬ ∃ E, Join S E Set.univ) :
    ∃ d, Nonempty (RegularFaces S d) := by
  rcases exact_obstruction h with ⟨_,p⟩|⟨_,hc,hn,he⟩
  · exact ⟨2,polygon_regular p⟩
  exact ⟨_,simplex_regular hc hn he⟩
end Info.Tables
