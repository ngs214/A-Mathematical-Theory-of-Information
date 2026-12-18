import Information.Orbit
import Information.Interval
noncomputable section
open Finset
open scoped Classical
namespace Info.Block

instance pairNonempty : Nonempty Pair4 := ⟨splitPair 0⟩

def permPair (g : Equiv.Perm Point) : Equiv.Perm Pair4 where
  toFun x := ⟨x.val.map g.toEmbedding, by rw [card_map,x.property]⟩
  invFun x := ⟨x.val.map g.symm.toEmbedding, by rw [card_map,x.property]⟩
  left_inv x := by ext; simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  right_inv x := by ext; simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

theorem perm_mem (g : Equiv.Perm Point) (x : Pair4) (y : Point) :
    g y ∈ (permPair g x).val ↔ y ∈ x.val := by
  change g y ∈ x.val.map g.toEmbedding ↔ _
  rw [mem_map_equiv,Equiv.symm_apply_apply]

theorem partner {x : Pair4} {y : Point} (hy : y ∈ x.val) :
    ∃ b, y ≠ b ∧ x.val = {y,b} := by
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp x.property
  rw [h] at hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · exact ⟨_,hab,h⟩
  · exact ⟨_,hab.symm,h.trans (pair_comm _ _)⟩

theorem map_pair {x x' : Pair4} {y y' : Point} (h : y ∈ x.val) (h' : y' ∈ x'.val) :
    ∃ g : Equiv.Perm Point, permPair g x = x' ∧ g y = y' := by
  obtain ⟨b,hb,hx⟩ := partner h
  obtain ⟨c,hc,hx'⟩ := partner h'
  let f := Equiv.swap y y'
  let r := Equiv.swap (f b) c
  have hf : f y = y' := Equiv.swap_apply_left _ _
  have hr : r y' = y' := Equiv.swap_apply_of_ne_of_ne
    (by rw [← hf]; exact f.injective.ne hb) hc
  have hg : (f.trans r) y = y' := by simp [hf,hr]
  have hg' : (f.trans r) b = c := Equiv.swap_apply_left _ _
  refine ⟨f.trans r,Subtype.ext ?_,hg⟩
  change x.val.map (f.trans r).toEmbedding = _
  simp only [hx,hx',map_insert,map_singleton,Equiv.coe_toEmbedding,hg,hg']

variable {n m : ℕ}

def W (n : ℕ) : Channel (X n) (Y n) := fun x =>
  ⟨fun y => if correct x y then stepSize n else 0,
   fun y => by dsimp only; split; unfold stepSize; positivity; exact le_rfl,
   by
     rw [← sum_filter,sum_const,row,nsmul_eq_mul,stepSize]
     push_cast
     rw [← mul_pow]
     norm_num⟩

theorem W_product (x : X n) (y : Y n) :
    (W n x).p y = ∏ i, (four (x i)).p (y i) := by
  by_cases h : correct x y
  · simp [W,h,stepSize,four,show ∀ i, y i ∈ (x i).val from h]
  · have he : ∃ i, y i ∉ (x i).val := not_forall.mp h
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (mem_univ i) (by simp [four,hi])]
    simp [W,h]

theorem W_support (x : X n) (y : Y n) : 0 < (W n x).p y ↔ correct x y := by
  have hp : 0 < stepSize n := by unfold stepSize; positivity
  by_cases h : correct x y <;> simp [W,hp,h]

def action (n : ℕ) : Symmetry (W n) (Fin n → Equiv.Perm Point) where
  row g := Equiv.piCongrRight (fun i => permPair (g i))
  col g := Equiv.piCongrRight g
  rows g h s := by
    funext i
    apply Subtype.ext
    change (s i).val.map (g i * h i).toEmbedding =
      ((s i).val.map (h i).toEmbedding).map (g i).toEmbedding
    rw [map_map]
    rfl
  cols _ _ _ := rfl
  preserve g s z := by
    have he : correct (fun i => permPair (g i) (s i)) (fun i => (g i) (z i)) ↔ correct s z :=
      forall_congr' fun i => perm_mem _ _ _
    change (if correct (fun i => permPair (g i) (s i)) (fun i => (g i) (z i)) then stepSize n else 0) = _
    simp only [he,W]
  orbit s z s' z' h h' := by
    rw [W_support] at h h'
    choose g a b using fun i => map_pair (h i) (h' i)
    exact ⟨g,funext a,funext b⟩

theorem point_score (e : X n → Fin m) (d : Fin m → Y n) :
    dot (Symmetry.supportReward (W n)) (play (idChan (Fin m)) (e,d)) = win e d := by
  unfold play
  rw [dot_map]
  simp only [dot,idChan,Law.pure,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,
    Symmetry.supportReward,W_support,uniform,states,win]
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  push_cast
  rfl

theorem eq_H {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
    [Nonempty I] [Nonempty C] (W : Channel I A) (F : B → C → ℝ) (v : ℝ)
    (h : ∀ e d, dot F (play W (e,d)) ≤ v)
    (k : ∃ e d, dot F (play W (e,d)) = v) : H W F = v := by
  refine le_antisymm (peak_le _ fun r => h r.1 r.2) ?_
  obtain ⟨e,d,hd⟩ := k
  exact hd.ge.trans (le_peak (fun r => dot F (play W r)) (e,d))

theorem simulation (n m : ℕ) (hm : 0 < m) :
    loss 1 (idChan (Fin m)) (W n) = 1 - S n m := by
  letI : NeZero m := ⟨hm.ne'⟩
  have h : H (idChan (Fin m)) (Symmetry.supportReward (W n)) = S n m := by
    refine eq_H _ _ _ ?_ ?_
    · intro e d
      rw [point_score]
      have hu := (success n m hm).2 Unit (Law.pure ()) (fun _ => e) (fun _ => d)
      simpa [Law.pure] using hu
    · obtain ⟨e,d,he⟩ := (success n m hm).1
      exact ⟨e,d,(point_score e d).trans he⟩
  rw [loss,(action n).orbit_overlap _ 1 one_pos,h,one_mul,min_eq_right (unit n m).2]
end Info.Block
