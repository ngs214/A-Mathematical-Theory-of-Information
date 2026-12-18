import Information.ScaleRound
import Information.Loss

/-! L6. Retain a cyclic window of a distinct outputs and redirect the rest.
    Uniform shifts give inclusion probability a/R for every output. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {X Y R I Z : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype Z] [Fintype I]

theorem sim_average {A : Channel I Z} {B : R → Channel X Y}
    (p : Law R) (h : ∀ i, Sim A (B i)) : Sim A (combine p B) := by
  choose q hq using fun i => (sim_mix A (B i)).mp (h i)
  let w : Law (Rule I Z X Y) := {
    p := fun u => ∑ i, p.p i * (q i).p u
    nonneg := fun u => sum_nonneg fun i _ => mul_nonneg (p.nonneg i) ((q i).nonneg _)
    total := by rw [sum_comm]; simp [← mul_sum,Law.total] }
  apply (sim_mix _ _).mpr
  refine ⟨w, fun x y => ?_⟩
  simp only [combine, hq, w, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem truncate_map (A : Chan) (f : A.X → A.Y) (n : ℕ+) (h : n.val ≤ size f) :
    ∃ C : Channel A.X A.Y, Sim (J n).W C ∧
      ∀ x, (n.val : ℝ) / rank f ≤ (C x).p (f x) := by
  let m : ℕ+ := ⟨size f,n.pos.trans_le h⟩
  let S := univ.image f
  let eqv : ↥S ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
  let idx (x : A.X) := eqv ⟨f x,mem_image_of_mem _ (mem_univ _)⟩
  let emb : Fin n ↪ Fin m := Fin.castLEEmb h
  let inv := Function.invFun emb
  let e (j : Fin m) (x : A.X) := inv (idx x + j)
  let d (j : Fin m) (k : Fin n) := (eqv.symm (emb k - j)).val
  let C (x : A.X) := (uniform m).map (fun j => d j (e j x))
  refine ⟨C,?_,fun x => ?_⟩
  · change Sim (idChan (Fin n)) C
    refine ⟨Fin m,inferInstance,uniform m,e,d,fun x y => ?_⟩
    simp only [map_id]
    simp [C,Law.map,mul_ite]
  let T := univ.image emb
  have hw (j : Fin m) :
      (if idx x + j ∈ T then (m.val : ℝ)⁻¹ else 0) ≤
        if d j (e j x) = f x then (uniform m).p j else 0 := by
    split
    · next hj =>
      obtain ⟨k,_,hk⟩ := mem_image.mp hj
      have he : e j x = k := by
        unfold e
        rw [← hk]
        exact Function.leftInverse_invFun emb.injective k
      have hd : d j k = f x := by
        unfold d
        rw [hk,add_sub_cancel_right]
        simp [idx]
      rw [he,hd,if_pos rfl]
      exact le_rfl
    · split
      · exact Law.nonneg _ _
      · exact le_rfl
  refine le_trans ?_ (sum_le_sum (s:=univ) fun j _ => hw j)
  have hh := Equiv.sum_comp (Equiv.addLeft (idx x)) (fun k => if k ∈ T then (m.val : ℝ)⁻¹ else 0)
  change (∑ j, if idx x + j ∈ T then (m.val : ℝ)⁻¹ else 0) = _ at hh
  rw [hh, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    show T.card = n.val by rw [show T = univ.image emb from rfl,
      card_image_of_injective _ emb.injective,card_univ,Fintype.card_fin]]
  rw [div_eq_mul_inv]
  exact le_rfl

theorem opt_truncate (A : Chan) (f : A.X → A.Y) :
    ∃ C : Channel A.X A.Y, Sim (J (a A)).W C ∧
      (0 < (opt A).p f → ∀ x, ((a A).val : ℝ) / rank f ≤ (C x).p (f x)) := by
  by_cases h : 0 < (opt A).p f
  · obtain ⟨C,hC,hc⟩ := truncate_map A f (a A) (size_ge h)
    exact ⟨C,hC,fun _ => hc⟩
  · let y := Classical.choice A.ny
    refine ⟨fun _ => Law.pure y,?_,fun hp => (h hp).elim⟩
    change Sim (idChan (Fin (a A))) _
    apply sim_pure (fun _ => 0) (fun _ => y)
    intro i j
    rw [map_id]
    rfl

theorem reciprocal_bound (p : Law R) (f : R → ℝ) (hp : ∀ i, 0 < p.p i → 0 < f i)
    {c : ℝ} (hc : 0 ≤ c) : c / avg p f ≤ avg p (fun i => c / f i) := by
  let m := avg p f
  have hm : 0 < m := by
    obtain ⟨i,hi⟩ := positive p
    refine sum_pos' ?_ ⟨i,mem_univ _,mul_pos hi (hp i hi)⟩
    intro j _
    rcases (p.nonneg j).eq_or_lt with h|h
    · simp [← h]
    · exact (mul_pos h (hp j h)).le
  have he (i : R) (hi : 0 < p.p i) : 2*c/m - (c/m^2)*f i ≤ c/f i := by
    have h := hp i hi
    have he : 2*c/m - (c/m^2)*f i = (2*c*m - c*f i)/m^2 := by
      field_simp
      ring
    rw [he, div_le_div_iff₀ (sq_pos_of_pos hm) h]
    nlinarith [mul_nonneg hc (sq_nonneg (f i - m))]
  apply le_trans _ (avg_mono p he)
  have ht : avg p (fun i => 2*c/m - (c/m^2)*f i) = 2*c/m - (c/m^2)*m := by
    conv_rhs => rhs; rhs; unfold m
    simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,Law.total,one_mul]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [ht]
  change c/m ≤ _
  apply le_of_eq
  field_simp
  ring

theorem overlap_bound (A : Chan) :
    ((a A).val : ℝ) / r A ≤ 1 - loss 1 (J (a A)).W A.W := by
  choose C hC h using opt_truncate A
  let u := fun f : A.X → A.Y => ((a A).val : ℝ) / rank f
  let B := combine (opt A) C
  have hl := (loss_game 1 (J (a A)).W A.W).2.1 B (sim_average (opt A) hC)
  have hp : 0 < ((a A).val : ℝ) := Nat.cast_pos.mpr (a A).pos
  have hg (f : A.X → A.Y) (hf : 0 < (opt A).p f) : ((a A).val : ℝ) ≤ rank f :=
    rank_ge (support (opt_realizes A) hf)
  have hu : ((a A).val : ℝ) / r A ≤ avg (opt A) u :=
    reciprocal_bound (opt A) rank (fun f hf => hp.trans_le (hg f hf)) hp.le
  rw [worst_eq] at hl
  suffices avg (opt A) u ≤ sInf (Set.range fun x => common 1 (A.W x) (B x)) by linarith
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let v (y : A.Y) (f : A.X → A.Y) := if f x = y then u f else 0
  calc
    _ = ∑ y, avg (opt A) (v y) := by
      simp only [avg,v,mul_ite,mul_zero]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      apply le_min
      · rw [opt_realizes A x y]
        apply sum_le_sum
        intro f _
        rcases ((opt A).nonneg f).eq_or_lt with hf|hf
        · simp [← hf]
        · simp only [v,id,mul_ite,mul_zero]
          split
          · exact mul_le_of_le_one_right hf.le
              ((div_le_one (hp.trans_le (hg f hf))).mpr (hg f hf))
          · exact le_rfl
      · rw [one_mul]
        exact avg_mono (opt A) (g:=fun f => (C f x).p y) fun f hf => by
          unfold v
          split
          · next he => rw [← he]; exact h f hf x
          · exact Law.nonneg _ _

theorem simulation_range (A : Chan) (d : ℕ+) :
    ((a A).val : ℝ) / r A ≤ 1 - loss 1 (J (a A)).W A.W ∧
    (a (tag A d)).val = d.val * (a A).val ∧
    r (tag A d) = d.val * r A ∧
    (∀ N : ℕ+, tag A d ≤ J N → (d.val : ℝ) * r A ≤ N.val) :=
  ⟨overlap_bound A,a_tag A d,r_tag A d,fun _ => reference_bound⟩
end Info.Scale
