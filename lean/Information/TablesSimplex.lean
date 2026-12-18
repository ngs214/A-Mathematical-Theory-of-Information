import Information.TablesPattern
noncomputable section
open Finset
open scoped Classical
namespace Info.Tables
variable {X Z : Type} [Fintype X] {d : ℕ} [NeZero d] {S : Z → Set X}

def force (F : Finset X) (c : ZMod d) (t : Digits X d) (x : X) : ZMod d :=
  t x + if h : F.Nonempty then (if x = h.choose then c - ∑ i ∈ F, t i else 0) else 0

omit [Fintype X] [NeZero d] in
theorem force_sum {F : Finset X} (h : F.Nonempty) (c : ZMod d) (t : Digits X d) :
    ∑ i ∈ F, force F c t i = c := by
  simp only [force,dif_pos h,sum_add_distrib,sum_ite_eq',if_pos h.choose_spec]
  exact add_sub_cancel _ _

theorem force_project {F : Finset X} (c : ZMod d) (B : Set X)
    (h : ∃ k ∈ F, k ∉ B) :
    ∃ e : Equiv.Perm (Digits X d), ∀ t, ∀ x ∈ B, force F c t x = (e t) x := by
  obtain ⟨k,hk,hk'⟩ := h
  have hn : F.Nonempty := ⟨k,hk⟩
  let u := hn.choose
  have hu : u ∈ F := hn.choose_spec
  by_cases hb : u ∈ B
  · have ne : u ≠ k := fun e => hk' (e ▸ hb)
    let e := fun (t : Digits X d) (x : X) => if x = k then t u else force F c t x
    have inj : Function.Injective e := by
      intro t s eq
      have eu : t u = s u := by simpa [e] using congrFun eq k
      have es : ∑ i ∈ F, t i = ∑ i ∈ F, s i := by
        have h' := congrFun eq u
        simp only [e,if_neg ne,force,dif_pos hn,show hn.choose = u from rfl,if_true,eu,
          add_right_inj,sub_right_inj] at h'
        exact h'
      have er : ∀ i, i ≠ k → t i = s i := by
        intro i hi
        by_cases hi' : i = u
        · rw [hi',eu]
        simpa [e,hi,force,hn,show hn.choose = u from rfl,hi'] using congrFun eq i
      have ee : ∑ i ∈ F.erase k, t i = ∑ i ∈ F.erase k, s i :=
        sum_congr rfl fun i hi => er i (mem_erase.mp hi).1
      rw [sum_erase_eq_sub hk,sum_erase_eq_sub hk,es] at ee
      funext i
      by_cases hi : i = k
      · rw [hi]
        exact sub_right_injective ee
      · exact er i hi
    refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj,rfl⟩),
      fun t x hx => ?_⟩
    exact (if_neg (show x ≠ k from fun he => hk' (he ▸ hx))).symm
  · refine ⟨Equiv.refl _,fun t x hx => ?_⟩
    have ne : x ≠ hn.choose := fun e => hb (show hn.choose ∈ B from e ▸ hx)
    simp [force,hn,ne]

/-- Every maximal intersection has cardinal d, and equal intersections impose
the same offset. Proper intersections place no constraints. -/
def faceWord (S : Z → Set X) (C : Finset X) (a : X) (d : ℕ) : Form X Z d :=
  fun i => let F := C.filter (fun x => x ∈ S i)
           if F.card = d then force F (if a ∈ F then 0 else 1) else id

theorem face_project {C : Finset X} {a : X} (i : Z) (B : Set X)
    (hk : (C.filter (fun x => x ∈ S i)).card = d →
      ∃ k ∈ C.filter (fun x => x ∈ S i), k ∉ B) :
    ∃ e : Equiv.Perm (Digits X d), ∀ t, ∀ x ∈ B, faceWord S C a d i t x = (e t) x := by
  unfold faceWord
  split
  · next h => exact force_project _ _ (hk h)
  · exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩

theorem face_local {C : Finset X} {a : X}
    (hf : ∀ i, (C.filter (fun x => x ∈ S i)).card ≤ d) (i j : Z) :
    ∃ e : Equiv.Perm (Digits X d), ∀ t, ∀ x ∈ S i ∩ S j,
      faceWord S C a d i t x = faceWord S C a d j (e t) x := by
  let F := fun z => C.filter (fun x => x ∈ S z)
  by_cases eq : F i = F j
  · refine ⟨Equiv.refl _,fun t x _ => ?_⟩
    unfold F at eq
    simp [faceWord,eq]
  have h : ∀ k l, F k ≠ F l → ∀ B : Set X, B ⊆ S l → (F k).card = d →
      ∃ x ∈ F k, x ∉ B := by
    intro k l ne B hb he
    by_contra! e
    apply ne
    exact Finset.eq_of_subset_of_card_le
      (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hb (e x hx)⟩) ((hf l).trans_eq he.symm)
  obtain ⟨e,h₁⟩ := face_project (S := S) (C := C) (a := a) i (S i ∩ S j)
    (h i j eq _ Set.inter_subset_right)
  obtain ⟨f,h₂⟩ := face_project (S := S) (C := C) (a := a) j (S i ∩ S j)
    (h j i (Ne.symm eq) _ Set.inter_subset_left)
  refine ⟨e.trans f.symm,fun t x hx => ?_⟩
  rw [h₁ t x hx,h₂ _ x hx,Equiv.trans_apply,Equiv.apply_symm_apply]

end Info.Tables
