import Information.ScaleDirect

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale

variable (A : Chan) (M : ℕ+) {p : ℝ}

theorem round_law (P : Law A.X) (hm : Fintype.card A.X < M.val) :
    ∃ e : Fin M → A.X, ∀ x, (1 - Fintype.card A.X / (M.val:ℝ))*P.p x ≤ (induced A e).p x := by
  let t : ℝ := M.val - Fintype.card A.X
  let N (x : A.X) := ⌈t * P.p x⌉₊
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.cast_le.mpr hm.le)
  have hn : Fintype.card (Σ x, Fin (N x)) ≤ Fintype.card (Fin M) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_sum]
    apply (sum_le_sum (s:=univ)
      (fun x _ => (Nat.ceil_lt_add_one (mul_nonneg ht (P.nonneg x))).le)).trans
    rw [sum_add_distrib,← mul_sum,P.total,mul_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact (sub_add_cancel _ _).le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  let e := Function.extend f Sigma.fst (fun _ => Classical.arbitrary A.X)
  refine ⟨e,fun x => ?_⟩
  have hc : N x ≤ (univ.filter (fun i => e i = x)).card := by
    have he : ∀ i : Fin (N x), e (f ⟨x,i⟩) = x := fun i =>
      f.injective.extend_apply _ _ _
    have hh := card_le_card_of_injOn (s:=univ) (t:=univ.filter fun i => e i = x)
      (fun i : Fin (N x) => f ⟨x,i⟩)
      (fun i _ => mem_filter.mpr ⟨mem_univ _,he i⟩)
      (fun i _ j _ hij => eq_of_heq (Sigma.mk.inj (f.injective hij)).2)
    simpa using hh
  have hM := (Nat.cast_pos (α:=ℝ)).mpr M.pos
  rw [induced_eq,le_div_iff₀ hM]
  calc
    _ = t * P.p x := by dsimp [t]; field_simp
    _ ≤ (N x:ℝ) := Nat.le_ceil _
    _ ≤ _ := Nat.cast_le.mpr hc

theorem psi_dom (P Q : Law A.X) (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, t * P.p i ≤ Q.p i) : t^(1/p)*Psi A P p ≤ Psi A Q p := by
  rw [← psi_scale A P _ ht (fun i => rfl)]
  apply sum_le_sum
  intro y _
  exact rpow_le_rpow (sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg ht (P.nonneg _)) (rpow_nonneg ((A.W i).nonneg _) _))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i)
      (rpow_nonneg ((A.W i).nonneg _) _)) (one_div_pos.mpr hp).le

theorem Ip_dom (P Q : Law A.X) (hp : 1 < p) {t : ℝ} (ht : 0 < t)
    (h : ∀ i, t * P.p i ≤ Q.p i) :
    Ip A P p - Ip A Q p ≤ -bits t / (p-1) := by
  have hp0 := zero_lt_one.trans hp
  have hn := sub_pos.mpr hp
  have he := psi_dom A P Q hp0 ht.le h
  have hl := Real.logb_le_logb_of_le one_lt_two
    (mul_pos (rpow_pos_of_pos ht _) (psi_pos A P hp0)) he
  rw [logb_mul (rpow_pos_of_pos ht _).ne' (psi_pos A P hp0).ne'] at hl
  have hb : logb 2 (t^(1/p)) = (1/p) * bits t := by
    rw [logb,Real.log_rpow ht,bits,logb,mul_div_assoc]
  rw [hb] at hl
  rw [Ip,Ip,if_neg hp.ne',if_neg hp.ne']
  have hm := mul_le_mul_of_nonneg_left hl (div_pos hp0 hn).le
  rw [mul_add,← mul_assoc,show p/(p-1)*(1/p) = 1/(p-1) by field_simp; ring,
    one_div,inv_mul_eq_div] at hm
  rw [neg_div]
  unfold bits
  unfold bits at hm
  linarith

theorem Chat_le (hp : 0 < p) : Chat A M p ≤ Cp A p :=
  peak_le _ fun e => Ip_le A (induced A e) hp

theorem rounded_gap (hp : 1 < p) (hm : Fintype.card A.X < M.val) :
    0 ≤ Cp A p - Chat A M p ∧
    Cp A p - Chat A M p ≤ -bits (1 - Fintype.card A.X / (M.val:ℝ)) / (p-1) := by
  have hp0 := zero_lt_one.trans hp
  obtain ⟨P,hP⟩ := at_cap A hp0
  obtain ⟨e,he⟩ := round_law A M P hm
  have ht : 0 < 1 - (Fintype.card A.X:ℝ)/M.val := sub_pos.mpr
    ((div_lt_one (Nat.cast_pos.mpr M.pos)).mpr (Nat.cast_lt.mpr hm))
  refine ⟨sub_nonneg.mpr (Chat_le _ _ hp0),?_⟩
  rw [← hP]
  exact (sub_le_sub_left
    (le_peak (fun f : Fin M → A.X => Ip A (induced A f) p) e) _).trans
      (Ip_dom A P (induced A e) hp ht he)

theorem products (B : Chan) (m : ℕ+) (hp : 0 < p) :
    Dp (J m) p = m.val ∧
    Dp (plus A B) p = Dp A p + Dp B p ∧
    Dp (times A B) p = Dp A p * Dp B p ∧
    (1 < p → Fintype.card A.X < M.val →
      0 ≤ Cp A p - Chat A M p ∧
      Cp A p - Chat A M p ≤ -bits (1 - Fintype.card A.X / (M.val:ℝ)) / (p-1)) ∧
    Tendsto (Cp A) (𝓝 1) (𝓝 (sSup (Set.range (mutualInfo A)))) :=
  ⟨Dp_ref _ hp,Dp_direct _ _ hp,Dp_product _ _ hp,rounded_gap _ _,cap_one _⟩

end Info.Scale
