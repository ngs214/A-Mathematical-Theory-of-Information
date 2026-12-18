import Information.ScaleDeriv
import Information.RankSibson
noncomputable section
open Real Finset
namespace Info.Scale
variable (A : Chan) (P : Law A.X)

def bayesInput (y : A.Y) (hy : 0 < out A P y) : Law A.X :=
  ⟨fun i => P.p i * (A.W i).p y / out A P y,
    fun i => div_nonneg (mul_nonneg (P.nonneg i) (Law.nonneg _ _)) hy.le,
    by rw [← sum_div];exact div_self hy.ne'⟩

def pairSum {X : Type} [Fintype X] (Q P : Law X) (p : ℝ) :=
  ∑ i, (Q.p i)^p * (P.p i)^(1-p)

theorem posterior_term (y : A.Y) (hy : 0 < out A P y) {p : ℝ} (hp : 0 < p) :
    out A P y * (pairSum (bayesInput A P y hy) P p)^(1/p) = root A P y p := by
  have ht : out A P y ^ p * pairSum (bayesInput A P y hy) P p = base A P y p := by
    rw [pairSum,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [bayesInput]
    rw [div_rpow (mul_nonneg (P.nonneg _) (Law.nonneg _ _)) hy.le,
      ← mul_assoc,mul_div_cancel₀ _ (rpow_pos_of_pos hy p).ne',
      mul_rpow (P.nonneg _) (Law.nonneg _ _),mul_right_comm]
    rcases (P.nonneg i).eq_or_lt with hi|hi
    · rw [← hi,zero_rpow hp.ne',zero_mul,zero_mul]
    rw [← rpow_add hi,add_sub_cancel,Real.rpow_one]
  have hn : 0 ≤ pairSum (bayesInput A P y hy) P p :=
    sum_nonneg fun i _ => mul_nonneg (rpow_nonneg (Law.nonneg _ _) _) (rpow_nonneg (P.nonneg i) _)
  rw [root,← ht,mul_rpow (rpow_nonneg hy.le _) hn,← rpow_mul hy.le,
    mul_one_div_cancel hp.ne',rpow_one]

theorem posterior_power {p : ℝ} (hp : 0 < p) :
    Psi A P p = ∑ y, if hy : 0 < out A P y then
      out A P y * (pairSum (bayesInput A P y hy) P p)^(1/p) else 0 := by
  apply sum_congr rfl
  intro y _
  split
  next hy => exact (posterior_term A P y hy hp).symm
  next hy =>
    have he : base A P y 1 = 0 := by
      simpa [base,out] using le_antisymm (le_of_not_gt hy) (out_nn A P y)
    change root A P y p = 0
    rw [root,base_null _ _ _ one_pos he hp,zero_rpow (one_div_pos.mpr hp).ne']

theorem offset_id {n : ℕ} {t : ℝ} (hn : 0 < n) (h : t < n) :
    (n:ℝ)/(n-t) - 1 = t/(n-t) ∧ t = n * (1 - 1/((n:ℝ)/(n-t))) := by
  have hp := sub_pos.mpr h
  constructor <;> field_simp
end Info.Scale
