import Information.TablesSimplex

noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X Z : Type} [Fintype X] {d : ℕ} [NeZero d] {S : Z → Set X}

def faceObstruction {C : Finset X} {a : X} (ha : a ∈ C) (hC : C.card = d+1)
    (hd : 1 < d)
    (hf : ∀ i, (C.filter (fun x => x ∈ S i)).card ≤ d)
    (he : ∀ x ∈ C, ∃ i, (C.filter (fun y => y ∈ S i)) = C.erase x) :
    Obstruction S d where
  word := faceWord S C a d
  uniform := by
    intro i x
    obtain ⟨e,h⟩ := face_project (S := S) (C := C) (a := a) (d := d) i {x}
      (fun h => Finset.exists_mem_ne (hd.trans_eq h.symm) x)
    exact ⟨e,fun t => h t x rfl⟩
  localTest := face_local hf
  blocked := by
    haveI : Fact (1 < d) := ⟨hd⟩
    refine ⟨a,fun A hA g h => ?_⟩
    have active : ∀ y ∈ C, y ∈ A := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne
        (show 1 < (C.erase a).card by rw [card_erase_of_mem ha,hC]; omega) y
      obtain ⟨i,hi⟩ := he z (mem_erase.mp hz).2
      have k : ∀ x ∈ C.erase z, x ∈ S i :=
        fun x hx => (mem_filter.mp (hi.symm ▸ hx : x ∈ C.filter (fun y => y ∈ S i))).2
      exact h.1 i a (k _ (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hz).1,ha⟩)) y
        (k _ (mem_erase.mpr ⟨Ne.symm hzy,hy⟩)) hA
    have eq : ∀ x ∈ C, (∑ y ∈ C.erase x, g y) = if x = a then 1 else 0 := by
      intro x hx
      obtain ⟨i,hi⟩ := he x hx
      obtain ⟨t,b,hb⟩ := h.2 i
      have hs : ∀ y ∈ C.erase x, y ∈ S i :=
        fun y hy => (mem_filter.mp (hi.symm ▸ hy : y ∈ C.filter (fun z => z ∈ S i))).2
      have hc : (C.erase x).card = d := by rw [card_erase_of_mem hx,hC]; omega
      have hn : (C.erase x).Nonempty := card_pos.mp (by omega)
      calc
        _ = ∑ y ∈ C.erase x, (b + faceWord S C a d i t y) :=
          sum_congr rfl fun y hy => hb y (hs y hy) (active y (mem_erase.mp hy).2)
        _ = _ := by
          rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc,ZMod.natCast_self,zero_mul,zero_add]
          unfold faceWord
          simp only [hi,hc,if_true]
          rw [force_sum hn]
          by_cases e : x = a
          · simp [e]
          · simp [mem_erase,Ne.symm e,ha,e]
    have hh := sum_congr rfl eq
    have hsum : (∑ x ∈ C, ∑ y ∈ C.erase x, g y) = 0 := by
      calc
        _ = ∑ x ∈ C, ((∑ y ∈ C, g y) - g x) :=
          sum_congr rfl fun _ hx => sum_erase_eq_sub hx
        _ = 0 := by
          rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hC,Nat.cast_add,ZMod.natCast_self,
            Nat.cast_one,zero_add,one_mul,sub_self]
    rw [hsum,sum_ite_eq',if_pos ha] at hh
    exact zero_ne_one hh

variable [Fintype Z] [Nonempty Z]

theorem obstruction (h : ¬ ∃ E, Join S E Set.univ) :
    ∃ d : ℕ, 1 < d ∧ Nonempty (Obstruction S d) := by
  by_cases hc : conformal S
  · obtain ⟨C,u,v,k⟩ := alternate_of_conformal h hc
    exact ⟨2,by decide,⟨cycleObstruction k⟩⟩
  obtain ⟨C,hC,hn,he⟩ := simplex hc
  let d := C.ncard - 1
  have hd : 1 < d := by unfold d; omega
  haveI : NeZero d := ⟨by omega⟩
  have heq : C.toFinset.card = C.ncard := by rw [Set.ncard_eq_toFinset_card,Set.toFinite_toFinset]
  have hk : C.toFinset.card = d+1 := by unfold d; omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < C.toFinset.card by omega)
  refine ⟨d,hd,⟨faceObstruction (S := S) ha hk hd ?_ ?_⟩⟩
  · intro i
    obtain ⟨x,hx,hxi⟩ := Set.not_subset.mp (hn i)
    have lt : (C.toFinset.filter (fun y => y ∈ S i)).card < C.toFinset.card := by
      apply Finset.card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro k
      exact hxi (mem_filter.mp (k (Set.mem_toFinset.mpr hx))).2
    omega
  · intro x hx
    obtain ⟨i,hi⟩ := he x (Set.mem_toFinset.mp hx)
    have hn' : x ∉ S i := by
      intro k
      apply hn i
      intro y hy
      by_cases eq : y = x
      · exact eq.symm ▸ k
      exact hi ⟨hy,eq⟩
    refine ⟨i,?_⟩
    ext y
    simp only [mem_filter,Set.mem_toFinset,mem_erase]
    exact ⟨fun m => ⟨fun e => hn' (e ▸ m.2),m.1⟩,fun m => ⟨m.2,hi ⟨m.2,m.1⟩⟩⟩

end Info.Tables
