import Information.TablesFloor
import Information.RankCopies
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces

variable {X Z : Type} {S : Z → Set X} {d : ℕ} [NeZero d] (H : RegularFaces S d)
variable {i : Z}

def alternateLetter (u : Letter d) : Letter d := (u.1,u.2+1)

theorem switched (u : Letter d) :
    (level (alternateLetter u)).val = ((level u).val + d) % (2*d) := by
  have h := ZMod.val_lt u.1
  have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hz u.2 with e|e
  · simp [level,alternateLetter,e,Nat.mod_eq_of_lt (by omega : u.1.val+d < 2*d)]
  have e' : (1:ZMod 2)+1 = 0 := by decide
  simp only [level,alternateLetter,e,e',one_ne_zero,if_true,if_false,add_zero]
  rw [show u.1.val+d+d = u.1.val+2*d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def switch {x : X} (hx : x ∈ S i) (u : H.Answer (S i)) : H.Answer (S i) :=
  ⟨fun y => if y = x then alternateLetter (u.val y) else u.val y,fun y hy => by
    have h : y ≠ x := fun e => hy (e.symm ▸ hx)
    simp [h,u.property.1 y hy],fun F hf k => by
      refine (sum_congr rfl ?_).trans (u.property.2 F hf k)
      intro y _
      by_cases h : y = x <;> simp [h,alternateLetter]⟩

variable [Fintype X] {r : ℝ}

theorem distinct (hr : 1 < r) {x y : X} (hx : x ∈ S i) (hy : y ∈ S i) (ne : x ≠ y) :
    (H.channel (one_pos.trans hr) i x).p ≠ (H.channel (one_pos.trans hr) i y).p := by
  intro e
  have hr' := one_pos.trans hr
  haveI := H.inhabited i
  have k (t : H.Answer (S i)) : t.val x = t.val y := by
    have q := congrFun e t
    rw [H.row_level hr' ⟨x,hx⟩,H.row_level hr' ⟨y,hy⟩] at q
    have hp := price_pos (d := d) hr'
    rw [div_left_inj' (by positivity),(pow_right_strictMono₀ hr).injective.eq_iff,
      Fin.val_inj] at q
    exact level_bij.injective q
  let t : H.Answer (S i) := Classical.arbitrary _
  have he := k (H.switch hx t)
  simp only [switch,if_true,if_neg ne.symm,k t] at he
  have h : (t.val y).2 + 1 = (t.val y).2 := congrArg Prod.snd he
  exact one_ne_zero (add_eq_left.mp h)

theorem count_level (x : S i) (j : Fin (2*d)) :
    let n := (univ.filter (fun t : H.Answer (S i) => level (t.val x.val) = j)).card
    n * (2*d) = Fintype.card (H.Answer (S i)) := by
  have hd := NeZero.pos d
  letI := H.inhabited i
  obtain ⟨a,rfl⟩ := level_bij.surjective j
  dsimp only
  simp only [level_bij.injective.eq_iff]
  have k := H.uniform_coord x.property a
  simp only [Law.map,uniform,flat,← sum_filter,sum_const,nsmul_eq_mul,
    letter_card,Nat.cast_mul,Nat.cast_ofNat] at k
  rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),one_mul] at k
  exact_mod_cast k

theorem split (hr : 1 < r) (M : ℕ) (hM : 0 < M) (hk : Fintype.card (H.Answer (S i)) ∣ M)
    (hi : (S i).Nonempty) :
    let K : Channel (S i) (H.Answer (S i)) := fun x => H.channel (one_pos.trans hr) i x.val
    Equivalent Set.univ K (Rank.copies K M hM hk) ∧
      ∀ x (j : Fin (2*d)),
        (univ.filter (fun w => (Rank.copies K M hM hk x).p w = r^j.val /
          (M * priceMean d r))).card = M / (2*d) := by
  have hdp := NeZero.pos d
  obtain ⟨x,hx⟩ := hi
  have hc : 2*d ∣ Fintype.card (H.Answer (S i)) := by
    have hd : 0 < 2*d := by positivity
    have h := H.count_level ⟨x,hx⟩ ⟨0,hd⟩
    exact ⟨_,(Eq.trans (Eq.symm h) (mul_comm _ _))⟩
  apply Rank.uniform_levels _ M d hM hk hc r _ hr (price_pos (one_pos.trans hr))
    (fun x t => level (t.val x.val)) _ (H.row_level (one_pos.trans hr))
  intro y j
  rw [← H.count_level y j]
  exact (Nat.mul_div_cancel _ (by positivity : 0 < 2*d)).symm

open Filter Topology

theorem price_one : priceMean d 1 = 1 := by
  have hd := NeZero.pos d
  simp only [priceMean,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,mul_one]
  exact one_div_mul_cancel (by positivity)

theorem levels_close {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hm : 0 < M) :
    ∃ q : ℚ, 1 < (q:ℝ) ∧ ∀ j : Fin (2*d),
      |(q:ℝ)^j.val / (M * priceMean d q) - 1/(M:ℝ)| < ε := by
  have e : ∀ᶠ r : ℝ in 𝓝 1, ∀ j : Fin (2*d),
      |r^j.val / (M * priceMean d r) - 1/(M:ℝ)| < ε := by
    apply eventually_all.mpr
    intro j
    have hp : Continuous (priceMean d) := continuous_const.mul (continuous_finset_sum _
      (fun i _ => continuous_id.pow _))
    have h : ContinuousAt (fun r : ℝ =>
        |r^j.val / (M * priceMean d r) - 1/(M:ℝ)|) 1 :=
      (((continuousAt_id.pow _).div (continuousAt_const.mul hp.continuousAt)
        (by simp only [price_one,mul_one];positivity)).sub continuousAt_const).abs
    apply h.tendsto.eventually_lt_const
    simpa [price_one] using hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (1:ℝ) < 1+δ by linarith)
  exact ⟨q,hq,h (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith)⟩

end Info.Tables.RegularFaces
