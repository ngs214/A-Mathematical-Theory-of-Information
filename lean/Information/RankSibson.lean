import Information.RankLabels

/-! Repeated input letters are grouped only *after* conditioning and
    ranking the uniform labels. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Scale
open scoped Classical Topology

lemma drop_null {J : Type} [Fintype J] (p : Info.Law J) (f : J → ℝ)
    (hz : ∀ j, p.p j = 0 → f j = 0) :
    (∑ j : {i // 0 < p.p i}, f j.1) = ∑ j, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p.p i) f]
  refine (add_zero _).symm.trans ?_
  congr 1
  exact (sum_eq_zero fun j _ => hz _ (le_antisymm (le_of_not_gt j.2) (p.nonneg _))).symm

variable {M : ℕ+} (A : Chan) (e : Fin M → A.X) {q r : ℝ}

lemma yLaw_out (y : A.Y) : (yLaw A e).p y = out A (induced A e) y := by
  rw [out, induced_sum A e (fun x => (A.W x).p y)]
  simp [yLaw,output,Tables.mass,uniformLabel,Scale.uniform,codeChannel,← mul_sum,div_eq_mul_inv,mul_comm]

lemma code_col_norm (y : Ypos A e) (hq : 0 < q) (hr : 1+r = 1/q) :
    posY A e y * V (posI A e y) r =
      ((M.val:ℝ)⁻¹) * (∑ i, col A e y.1 i ^ q) ^ (1/q) := by
  have hy := (posY A e).pos y
  have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
  have ht (s : ℝ) (hs : 0 < s) (b : ℝ) (hb : 0 ≤ b) :
      s * b^(1/q) = (s^q * b)^(1/q) := by
    rw [mul_rpow (by positivity) hb, ← rpow_mul hs.le, mul_one_div_cancel hq.ne', rpow_one]
  have hq' : psum (posI A e y) r = ∑ i, ((iLaw A e y).p i)^q := by
    unfold psum
    rw [hr, one_div, one_div, inv_inv]
    exact drop_null _ (fun i => ((iLaw A e y).p i)^q) (by intro i hi; dsimp; rw [hi, zero_rpow hq.ne'])
  have hc (i : Fin M) : 0 ≤ col A e y.1 i := (A.W _).nonneg _
  rw [V,hr,hq',ht _ hy _ (sum_nonneg fun i _ => rpow_nonneg ((iLaw A e y).nonneg _) _),
    ht _ (inv_pos.mpr hM) _ (sum_nonneg fun i _ => rpow_nonneg (hc i) _),mul_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_rpow hy.le ((iLaw A e y).nonneg _), col_post, mul_rpow (by positivity) (hc i)]

lemma code_B (hq : 0 < q) (hr : 1+r = 1/q) :
    (posY A e).mean (fun y => V (posI A e y) r) = (M.val:ℝ)^r * Psi A (induced A e) q := by
  have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
  have he (y : A.Y) (hy : (yLaw A e).p y = 0) :
      (M.val:ℝ)⁻¹ * (∑ i, col A e y i ^ q) ^ (1/q) = 0 := by
    have h0 (i : Fin M) : col A e y i = 0 := by
      have h := mass_ge (source_nn (uniformLabel M)) (codeChannel A e) y i
      have h1 : (M.val:ℝ)⁻¹ * col A e y i ≤ 0 := h.trans_eq hy
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (inv_pos.mpr hM)) ((A.W _).nonneg _)
    simp [h0,zero_rpow hq.ne',zero_rpow (inv_pos.mpr hq).ne']
  unfold Law.mean
  simp_rw [fun y => code_col_norm A e y hq hr]
  rw [drop_null _ _ he,Psi,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [induced_sum A e (fun x => (A.W x).p y ^ q)]
  have hs : 0 ≤ ∑ i, col A e y i ^ q :=
    sum_nonneg fun i _ => rpow_nonneg ((A.W _).nonneg _) _
  change _ = (M.val:ℝ)^r * ((∑ i, col A e y i ^ q) / M.val)^(1/q)
  rw [div_rpow hs hM.le,← hr, rpow_add hM, rpow_one, ← mul_div_assoc]
  field_simp
  ring

lemma code_I_zero :
    bits M.val - arimoto (posY A e) (posI A e) 0 = mutualInfo A (induced A e) := by
  have hi : mutualInfo A (induced A e) =
      avg (codeLaw A e) (fun a => bits (col A e a.2 a.1 / (yLaw A e).p a.2)) := by
    rw [mutualInfo, sum_comm, avg, Fintype.sum_prod_type, sum_comm (s:=univ (α:=Fin M))]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_assoc, yLaw_out, codeLaw, Scale.uniform, col]
    rw [induced_sum A e (fun x => (A.W x).p y * bits ((A.W x).p y / out A (induced A e) y)),
      ← mul_sum, div_eq_mul_inv, mul_comm]
  rw [hi, disintegrate_code A e (fun i y => bits (col A e y i / (yLaw A e).p y)),
    arimoto, if_pos rfl]
  have hw (y : Ypos A e) (i : Ipos A e y) :
      bits (col A e y.1 i.1 / (yLaw A e).p y.1) = bits M.val - -logb 2 (posI A e y i) := by
    have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
    have he : col A e y.1 i.1 / (yLaw A e).p y.1 = M.val * posI A e y i := by
      have hp := col_post A e y i.1
      rw [inv_mul_eq_div, eq_div_iff hM.ne'] at hp
      rw [div_eq_iff y.2.ne', ← hp]
      change posY A e y * posI A e y i * (M.val:ℝ) = M.val * posI A e y i * posY A e y
      ring
    rw [he, bits, bits, logb_mul hM.ne' ((posI A e y).pos i).ne',sub_neg_eq_add]
  simp_rw [hw, Law.mean_sub, Law.mean_const]

lemma code_I (hq : 0 < q) (hr : 1+r = 1/q) :
    bits M.val - arimoto (posY A e) (posI A e) r = Ip A (induced A e) q := by
  by_cases he : q = 1
  · subst q
    have h0 : r = 0 := by norm_num at hr; exact hr
    rw [h0, Ip, if_pos rfl]
    exact code_I_zero A e
  have hM : 0 < (M.val:ℝ) := Nat.cast_pos.mpr M.pos
  have hq' := (eq_div_iff hq.ne').mp hr
  have h0 : r ≠ 0 := by intro e; apply he; rw [e, add_zero, one_mul] at hq'; exact hq'
  have hp := (posY A e).mean_pos (fun y => V_pos (posI A e y) r)
  rw [code_B A e hq hr] at hp
  have hp' := pos_of_mul_pos_right hp (rpow_pos_of_pos hM r).le
  rw [arimoto, if_neg h0, code_B A e hq hr, Ip, if_neg he]
  unfold bits
  rw [logb_mul (rpow_pos_of_pos hM _).ne' hp'.ne', logb_rpow_eq_mul_logb_of_pos hM]
  have hx : q-1 ≠ 0 := sub_ne_zero.mpr he
  field_simp
  linarith [congrArg (fun z => z * logb 2 (Psi A (induced A e) q)) hq']

end Info.Rank
