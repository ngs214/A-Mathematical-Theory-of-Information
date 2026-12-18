import Information.ScaleExtremum

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
variable {X : Type} [Fintype X] [Nonempty X]
theorem normalize_law (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ∃ P : Law X, ∀ x, v x = (∑ i, v i) * P.p x := by
  rcases (sum_nonneg (s:=univ) fun i _ => hv i).eq_or_lt with h|h
  · refine ⟨Classical.arbitrary _,fun x => ?_⟩
    rw [← h,zero_mul]
    exact ((single_le_sum (f:=v) (fun i _ => hv i) (mem_univ x)).trans_eq h.symm).antisymm (hv x)
  · refine ⟨⟨fun x => v x / (∑ i, v i), fun x => div_nonneg (hv x) h.le,
      by rw [← sum_div,div_self h.ne']⟩,fun x => ?_⟩
    exact (mul_div_cancel₀ _ h.ne').symm

variable (A B : Chan) {p : ℝ}
theorem psi_scale (P : Law A.X) (v : A.X → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ i, v i = t * P.p i) :
    (∑ y, (∑ i, v i * (A.W i).p y ^ p)^(1/p)) = t^(1/p)*Psi A P p := by
  unfold Psi
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [hv,mul_assoc,← mul_sum]
  exact mul_rpow ht (base_nn A P y p)

theorem psi_indep (P : Law A.X) (Q : Law B.X) :
    Psi (times A B) (P.prod Q) p = Psi A P p * Psi B Q p := by
  simp only [Psi,times,Law.prod,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have hb := mul_rpow (z:=1/p) (base_nn A P y p) (base_nn B Q z p)
  unfold base at hb
  rw [← hb,sum_mul]
  apply congrArg (fun a : ℝ => a^(1/p))
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_rpow ((A.W i).nonneg y) ((B.W j).nonneg z)]
  ring

theorem psi_conditional (P : Law (times A B).X) :
    ∃ (Q : Law A.X) (R : A.Y → Law B.X),
      Psi (times A B) P p = ∑ y, root A Q y p * Psi B (R y) p := by
  let Q : Law A.X := ⟨fun i => ∑ j : B.X, P.p (i,j),
    fun _ => sum_nonneg (fun _ _ => P.nonneg _),by
      simpa only [times,Fintype.sum_prod_type] using P.total⟩
  let v (y : A.Y) (j : B.X) := ∑ i : A.X, P.p (i,j) * (A.W i).p y ^ p
  have hv (y : A.Y) (j : B.X) : 0 ≤ v y j :=
    sum_nonneg fun i _ => mul_nonneg (P.nonneg _) (rpow_nonneg ((A.W i).nonneg _) _)
  choose R hR using fun y => normalize_law (v y) (hv y)
  refine ⟨Q,R,?_⟩
  simp only [Psi,times,Law.prod,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  have he : base A Q y p = ∑ j, v y j := by
    rw [sum_comm (f:=fun j i => P.p (i,j) * (A.W i).p y ^ p)]
    simp [base,Q,v,sum_mul]
  have hb := psi_scale B (p:=p) _ _ (sum_nonneg fun j _ => hv y j) (hR y)
  unfold Psi at hb
  rw [root,he,← hb]
  apply sum_congr rfl
  intro z _
  apply congrArg (fun a : ℝ => a^(1/p))
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold v
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_rpow ((A.W i).nonneg _) ((B.W j).nonneg _),mul_assoc]

theorem Dp_product_away (hp : 0 < p) (hne : p ≠ 1) :
    Dp (times A B) p = Dp A p * Dp B p := by
  apply Dp_of_extreme _ hp hne (mul_nonneg (Dp_pos _ _).le (Dp_pos _ _).le)
  · intro P
    obtain ⟨Q,R,h⟩ := psi_conditional A B (p:=p) P
    rw [h,mul_rpow (Dp_pos _ _).le (Dp_pos _ _).le]
    have hs := ByOrder.sum fun y => (psi_extreme B (R y) hp hne).mul
      (show 0 ≤ root A Q y p from rpow_nonneg (base_nn A Q y p) _)
    rw [← sum_mul,mul_comm] at hs
    rw [mul_comm]
    exact hs.trans ((psi_extreme A Q hp hne).mul (rpow_nonneg (Dp_pos _ _).le _))
  · obtain ⟨Q,hQ⟩ := at_Dp A hp hne
    obtain ⟨R,hR⟩ := at_Dp B hp hne
    exact ⟨Q.prod R,by rw [psi_indep,hQ,hR,mul_rpow (Dp_pos _ _).le (Dp_pos _ _).le]⟩

theorem Dp_product (hp : 0 < p) : Dp (times A B) p = Dp A p * Dp B p := by
  rcases eq_or_ne p 1 with h|h
  · subst p
    exact at_one_of_away (Dp (times A B)) (fun q => Dp A q * Dp B q)
      (continuousAt_Dp _) ((continuousAt_Dp _).mul (continuousAt_Dp _))
      (fun q h => Dp_product_away A B (zero_lt_one.trans h) h.ne')
  exact Dp_product_away A B hp h
end Info.Scale
