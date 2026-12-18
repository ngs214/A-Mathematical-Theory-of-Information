import Information.ClosingGap
noncomputable section
open Finset
open scoped Classical
namespace Info.Mark
open Block
abbrev bit := idChan (Fin 2)
abbrev reward := Symmetry.supportReward four
theorem four_pos (E : Pair4) (y : Point) : 0 < (four E).p y ↔ y ∈ E.val := by
  by_cases h : y ∈ E.val <;> norm_num [four,h]
def action : Symmetry four (Equiv.Perm Point) where
  row := permPair
  col := id
  rows g h s := by
    apply Subtype.ext
    change s.val.map (g*h).toEmbedding = (s.val.map h.toEmbedding).map g.toEmbedding
    rw [map_map];rfl
  cols _ _ _ := rfl
  preserve g s z := by
    simp only [four,id,perm_mem]
  orbit _ _ _ _ h h' := map_pair ((four_pos _ _).mp h) ((four_pos _ _).mp h')

theorem pairs : Fintype.card Pair4 = 6 := by decide
theorem play_in {m : ℕ} (e : Pair4 → Fin m) (d : Fin m → Point) :
    dot reward (play (idChan (Fin m)) (e,d)) =
      (univ.filter fun E : Pair4 => d (e E) ∈ E.val).card / (6:ℝ) := by
  unfold play
  rw [dot_map]
  simp only [dot,idChan,Law.pure,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,
    reward,Symmetry.supportReward,four_pos,uniform,pairs]
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  norm_num

theorem names {m : ℕ} [NeZero m] (hm : m = 2 ∨ m = 3) :
    H (idChan (Fin m)) reward = (3+(m:ℝ))/6 := by
  apply eq_H
  · intro e d
    rw [play_in]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    let s := univ.image d
    have hs : (univ.filter fun E : Pair4 => d (e E) ∈ E.val) ⊆ starts s := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,_,mem_image_of_mem d (mem_univ _),(mem_filter.mp hx).2⟩
    have hc : s.card ≤ m := card_image_le.trans (by simp)
    exact_mod_cast (card_le_card hs).trans ((Block.short s).trans (Nat.add_le_add_left hc 3))
  let d : Fin m → Point := fun i => i.castLE (by omega)
  let e : Pair4 → Fin m := fun E => if h : ∃ i, d i ∈ E.val then h.choose else 0
  refine ⟨e,d,?_⟩
  rw [play_in]
  have he : (univ.filter fun E : Pair4 => d (e E) ∈ E.val) = starts (univ.image d) := by
    ext E
    simp only [starts,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun h => ⟨_,⟨e E,rfl⟩,h⟩
    rintro ⟨_,⟨i,rfl⟩,hi⟩
    have h : ∃ i, d i ∈ E.val := ⟨i,hi⟩
    simp only [e,dif_pos h,h.choose_spec]
  have hc : (starts (univ.image d)).card = 3 + m := by
    unfold d
    rcases hm with rfl|rfl <;> decide
  rw [he,hc]
  push_cast
  rfl

theorem bit_loss : loss 1 bit four = 1/6 := by
  rw [loss,action.orbit_overlap _ _ one_pos,names (Or.inl rfl)]
  norm_num
theorem three : Sim (idChan (Fin 3)) four := by
  apply (loss_zero _ _).mp
  rw [loss,action.orbit_overlap _ _ one_pos,names (Or.inr rfl)]
  norm_num
theorem transmit : Sim four bit := by
  apply sim_pure splitPair whichHalf
  have h : ∀ b y, y ∈ (splitPair b).val → whichHalf y = b := by decide
  intro b z
  simp only [bit,idChan,Law.pure,Law.map]
  by_cases he : b = z
  · subst z
    rw [if_pos rfl,← (four (splitPair b)).total]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ (splitPair b).val
    · simp [h _ _ hi]
    simp [four,hi]
  rw [if_neg he]
  symm
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ (splitPair b).val
  · simp [h _ _ hi,he]
  simp [four,hi]

def mark (E : Pair4) (i : Point) := (uniform Pair4).p E * (four E).p i
theorem mark_eq : mark = fun E i => (1/2:ℝ)*reward E i := by
  funext E i
  simp only [mark,reward,Symmetry.supportReward,four_pos]
  simp only [four]
  split <;> norm_num [mul_comm]

theorem H_bound {I Y X U : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype U]
    [Nonempty I] [Nonempty U] (A : Channel I Y) (F : X → U → ℝ) : H A F ≤ N F := by
  obtain ⟨C,_,he⟩ := H_attain A F
  rw [he]
  exact sum_le_sum fun x _ => by simpa [mul_comm] using (C x).avg_le (F x) (le_peak _)
theorem values : N mark = 1/2 ∧ H four mark = 1/2 ∧ H bit mark = 5/12 := by
  have hx : H four reward = 1 := by
    have he := (loss_zero _ _).mpr (sim_refl four)
    rw [loss,action.orbit_overlap _ _ one_pos,one_mul] at he
    apply le_antisymm
    · exact (H_bound four reward).trans (Symmetry.reward_norm four)
    linarith [min_le_right (1:ℝ) (H four reward)]
  have hn := le_antisymm (Symmetry.reward_norm four) (hx.ge.trans (H_bound four reward))
  rw [mark_eq,← direct,H_scale _ _ _ (by norm_num),direct,hn,
    H_scale _ _ _ (by norm_num),H_scale _ _ _ (by norm_num),hx,names (Or.inl rfl)]
  norm_num
end Info.Mark
