import Information.TablesOneBit
import Information.ScaleOps
noncomputable section
open Finset
open scoped Classical
namespace Info.OneBit

def reward (j : Bool) (x : Pair4) (u : Table) : ℝ := win j x u / 6

def questions (x : Pair4) (u : Table) : ℝ := (reward false x u + reward true x u) / 2

def bit := idChan (Fin 2)

theorem play_bit (e : Pair4 → Fin 2) (d : Fin 2 → Table) (F : Pair4 → Table → ℝ) :
    dot F (play bit (e,d)) = ∑ x, F x (d (e x)) := by
  unfold play
  rw [dot_map]
  simp [dot,bit,idChan,Law.pure,mul_ite]

theorem generic_bit {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
    (F : X → U → ℝ) (v : ℝ)
    (h : ∀ (e : X → Fin 2) (d : Fin 2 → U), (∑ x, F x (d (e x))) ≤ v) : H bit F ≤ v := by
  let B : Scale.Chan := ⟨Fin 2,Fin 2,bit⟩
  obtain ⟨e,d,he⟩ := Scale.achieve B F
  change Scale.value B F ≤ v
  rw [he,Scale.gain_eq]
  unfold play
  rw [dot_map]
  simpa [dot,B,bit,idChan,Law.pure,mul_ite] using h e d

theorem bit_bound : H bit questions ≤ 11/12 := by
  refine generic_bit _ _ ?_
  intro e d
  have hh : ∀ x u, questions x u = (both x u : ℝ) / 12 := by
    intro x u
    unfold questions reward both
    push_cast
    ring
  simp_rw [hh,← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast eleven e d) (by norm_num)

def coin : Channel Pair4 Table :=
  combine (uniform Bool) (fun b => play bit (encode b,decode))

theorem coin_sim : Sim bit coin :=
  ⟨Bool,inferInstance,uniform Bool,encode,fun _ => decode,fun _ _ => rfl⟩

theorem coin_score (j : Bool) : dot (reward j) coin = 11/12 := by
  rw [coin,mixed_dot,Fintype.sum_bool,play_bit,play_bit]
  simp only [reward,← sum_div,← Nat.cast_sum,uniform,Fintype.card_bool]
  have h : ((∑ x, win j x (decode (encode false x))) : ℝ) +
      ((∑ x, win j x (decode (encode true x))) : ℝ) = 11 := by
    exact_mod_cast exact_count j
  push_cast at *
  linarith

theorem questions_value : H bit questions = 11/12 := by
  have hk : dot questions coin = (dot (reward false) coin + dot (reward true) coin) / 2 := by
    simp only [dot,questions,add_div,add_mul,div_mul_eq_mul_div,sum_add_distrib,← sum_div]
  refine le_antisymm bit_bound ((through questions coin_sim).trans_eq' ?_)
  rw [hk,coin_score,coin_score]
  norm_num

theorem bound (j : Bool) {I Y : Type} [Fintype I] [Nonempty I] [Fintype Y]
    (A : Channel I Y) : H A (reward j) ≤ 1 := by
  obtain ⟨C,_,hc⟩ := H_attain A (reward j)
  rw [hc]
  have he : ∀ x, (∑ u, reward j x u * (C x).p u) ≤ 1/6 := by
    intro x
    simp_rw [mul_comm (reward j _ _)]
    apply Law.avg_le
    intro u
    unfold reward win
    split <;> norm_num
  apply (sum_le_sum (s := univ) fun x _ => he x).trans
  norm_num [show Fintype.card Pair4 = 6 by decide]

theorem individual (j : Bool) : H bit (reward j) = 1 ∧ H four (reward j) = 1 := by
  constructor
  · refine le_antisymm (bound _ _) ?_
    have he : Sim bit (play bit (informed j,informed_decode)) :=
      sim_pure _ _ (fun _ _ => rfl)
    refine le_trans ?_ (through (reward j) he)
    rw [play_bit]
    norm_num [reward,informed_perfect,show Fintype.card Pair4 = 6 by decide]
  · refine le_antisymm (bound _ _) ?_
    have hs : Sim four (play four (id,name)) := sim_pure _ _ (fun _ _ => rfl)
    refine le_trans ?_ (through (reward j) hs)
    unfold play
    rw [dot_map]
    have he : ∀ x y, reward j x (name y) * (four x).p y = 1/6 * (four x).p y := by
      intro x y
      by_cases h : y ∈ x.val
      · simp [reward,point_perfect j x y h]
      · simp [four,h]
    simp only [dot,id_eq,he,← mul_sum,Law.total,mul_one]
    norm_num [show Fintype.card Pair4 = 6 by decide]

end Info.OneBit
