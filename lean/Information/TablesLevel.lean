import Information.TablesTranslate
import Information.ScaleMap
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces

variable {X Z : Type} {S : Z → Set X} {d : ℕ} [NeZero d] (H : RegularFaces S d)

def level (u : Letter d) : Fin (2*d) :=
  ⟨u.1.val + if u.2 = 0 then 0 else d,by have := ZMod.val_lt u.1; split <;> omega⟩

theorem level_mod (u : Letter d) : ((level u).val : ZMod d) = u.1 := by
  simp only [level]
  split <;> simp [ZMod.natCast_zmod_val,ZMod.natCast_self]

theorem letter_card : Fintype.card (Letter d) = 2*d := by
  rw [Fintype.card_prod,ZMod.card,ZMod.card,Nat.mul_comm]

theorem level_bij : Function.Bijective (level (d := d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [letter_card,Fintype.card_fin]⟩
  intro x y e
  have k : x.1 = y.1 := by rw [← level_mod x,e,level_mod]
  apply Prod.ext k
  have h := congrArg Fin.val e
  simp only [level,k] at h
  have hd := NeZero.ne d
  have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hz x.2 with a|a <;> rcases hz y.2 with b|b <;> simp [a,b,hd] at h ⊢

def priceMean (d : ℕ) (r : ℝ) := (1 / (2*(d:ℝ))) * ∑ j : Fin (2*d), r^j.val

theorem price_pos {r : ℝ} (hr : 0 < r) : 0 < priceMean d r := by
  have h : 0 < d := NeZero.pos _
  letI : NeZero (2*d) := ⟨by omega⟩
  exact mul_pos (by positivity) (sum_pos (fun _ _ => by positivity) univ_nonempty)

variable [Fintype X] {r : ℝ} (hr : 0 < r)

theorem norm_level {i : Z} {x : X} (hx : x ∈ S i) (r : ℝ) :
    (∑ t, (H.uniform i).p t * r^(level (t.val x)).val) = priceMean d r := by
  rw [← Scale.push_avg (H.uniform i) (fun t => t.val x) (fun a => r^(level a).val)]
  simp only [H.uniform_coord hx,letter_card,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  rw [priceMean]
  exact congrArg _ (Equiv.sum_comp (Equiv.ofBijective _ level_bij) (fun j => r ^ j.val))

def channel (i : Z) : Channel X (H.Answer (S i)) := fun x =>
  if hx : x ∈ S i then
    ⟨fun t => (H.uniform i).p t * r^(level (t.val x)).val / priceMean d r,
      fun t => div_nonneg (mul_nonneg ((H.uniform i).nonneg _) (pow_nonneg hr.le _)) (price_pos hr).le,
      by rw [← sum_div,H.norm_level hx,div_self (price_pos hr).ne']⟩
  else H.uniform i

theorem row {i : Z} {x : X} (hx : x ∈ S i) (t : H.Answer (S i)) :
    (H.channel hr i x).p t =
      (H.uniform i).p t * r^(level (t.val x)).val / priceMean d r := by
  simp only [channel,dif_pos hx]

theorem row_level {i : Z} (x : S i) (t : H.Answer (S i)) :
    (H.channel hr i x.val).p t =
      r^(level (t.val x.val)).val / (Fintype.card (H.Answer (S i)) * priceMean d r) := by
  rw [H.row hr x.property]
  simp only [uniform,flat,one_div,div_eq_mul_inv]
  ring

end Info.Tables.RegularFaces
