import Information.ScaleSim

/-! Success law and L8, comparisons.tex:273–316. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

def survival (A : Chan) (k : ℕ) := pm A (powTwo k)
def mass (A : Chan) (k : ℕ) := survival A k - survival A (k+1)
def prob (A : Chan) (E : Set ℕ) := ∑' i, if i ∈ E then mass A i else 0
def windowErr (A : Chan) (k l : ℕ) := err A (J (powTwo k)) + simErr A (powTwo l)

theorem survival_zero (A : Chan) : survival A 0 = 1 := pm_one A

theorem mass_nonneg (A : Chan) (k : ℕ) : 0 ≤ mass A k := by
  apply sub_nonneg.mpr
  apply pm_antitone
  change 2^k ≤ 2^(k+1)
  rw [pow_succ]
  omega

theorem survival_vanish (A : Chan) : Tendsto (survival A) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => (Fintype.card A.Y : ℝ) / (2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  apply squeeze_zero (fun k => (pm_unit A (powTwo k)).1) _ hh
  intro k
  simpa [survival,powTwo] using pm_count A (powTwo k)

theorem has_tail (A : Chan) (k : ℕ) :
    HasSum (fun i : ℕ => if k ≤ i then mass A i else 0) (survival A k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by split; exact mass_nonneg _ _; exact le_rfl) _).mpr
  have hh (n : ℕ) (h : k ≤ n) :
      (∑ i ∈ range n, if k ≤ i then mass A i else 0) = survival A k - survival A n := by
    induction n,h using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact sum_eq_zero fun i hi => if_neg (not_le_of_gt (mem_range.mp hi))
    | succ n hn ih =>
      rw [sum_range_succ,ih,if_pos hn,mass]
      ring
  have ht := (tendsto_const_nhds (x:=survival A k)).sub (survival_vanish A)
  rw [sub_zero] at ht
  exact ht.congr' ((eventually_ge_atTop k).mono fun n hn => (hh n hn).symm)

theorem law_total (A : Chan) : HasSum (mass A) 1 := by
  simpa [survival_zero] using has_tail A 0

theorem has_below (A : Chan) (k : ℕ) :
    HasSum (fun i : ℕ => if i < k then mass A i else 0) (1 - survival A k) := by
  apply ((law_total A).sub (has_tail A k)).congr_fun
  intro i
  by_cases h : k ≤ i <;> simp [h,not_lt_of_ge,show i < k ↔ ¬ k ≤ i from lt_iff_not_ge _ _]

theorem law_tail (A : Chan) (k : ℕ) : prob A {i | k ≤ i} = pm A (powTwo k) := by
  unfold prob
  apply HasSum.tsum_eq
  apply (has_tail A k).congr_fun
  intro i
  by_cases h : k ≤ i <;> simp [h]

theorem law_below (A : Chan) (k : ℕ) :
    prob A {i | i < k} = err A (J (powTwo k)) := by
  unfold prob err
  rw [pm_loss]
  apply HasSum.tsum_eq
  apply (has_below A k).congr_fun
  intro i
  by_cases h : i < k <;> simp [h]

theorem law_above (A : Chan) (l : ℕ) : prob A {i | l < i} = survival A (l+1) := by
  rw [show {i | l < i} = {i | l+1 ≤ i} from rfl]
  exact law_tail _ _

theorem outside (A : Chan) (k l : ℕ) (h : k ≤ l) :
    prob A {i | i < k ∨ l ≤ i} = 1 - survival A k + survival A l := by
  have hh := (has_below A k).add (has_tail A l)
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro i
  simp only [Set.mem_setOf_eq, Pi.add_apply]
  split_ifs <;> first | omega | ring

theorem window (A : Chan) (k l b : ℕ) (h : k ≤ l) (hb : 1 ≤ b) :
    prob A {i | i ∉ Set.Ico k (l+b)} - ((2:ℝ)^b)⁻¹ ≤ windowErr A k l ∧
    windowErr A k l ≤ prob A {i | i ∉ Set.Icc k l} := by
  have h₁ : {i | i ∉ Set.Ico k (l+b)} = {i | i < k ∨ l+b ≤ i} := by
    ext i; simp only [Set.mem_setOf_eq,Set.mem_Ico]; omega
  have h₂ : {i | i ∉ Set.Icc k l} = {i | i < k ∨ l+1 ≤ i} := by
    ext i; simp only [Set.mem_setOf_eq,Set.mem_Icc]; omega
  rw [h₁,h₂,outside A _ _ (by omega),outside A _ _ (by omega),windowErr,err,pm_loss]
  have ha := code_lower A (powTwo (l+b)) (powTwo l)
  have he : ((powTwo l).val:ℝ) / (powTwo (l+b)).val = ((2:ℝ)^b)⁻¹ := by
    simp [powTwo,pow_add,div_eq_mul_inv,← mul_assoc,mul_comm]
  rw [he] at ha
  have hc : simErr A (powTwo l) ≤ pm A (powTwo (l+1)) := by
    have hh : powTwo (l+1) = 2 * powTwo l := by
      apply PNat.eq
      change 2^(l+1) = 2 * 2^l
      rw [pow_succ,mul_comm]
    rw [hh]
    exact code_upper_even _ _
  unfold survival
  constructor <;> linarith

theorem window_values {X U : Type} [Fintype X] [Fintype U] [Nonempty U] [Nonempty X]
    (A : Chan) (k l : ℕ) (F : X → U → ℝ) (hf : ∀ x u, 0 ≤ F x u) (hn : N F ≤ 1) :
    value (J (powTwo k)) F - prob A {i | i < k} ≤ value A F ∧
    value A F ≤ value (J (powTwo l)) F + prob A {i | l < i} := by
  rw [law_below, law_above]
  have ht (B C : Chan) : value C F - value B F ≤ err B C := by
    have h := full_upper 1 zero_le_one B.W C.W F hf
    rw [one_mul] at h
    exact h.trans (mul_le_of_le_one_left (loss_nonneg _ _ _) hn)
  have hh : powTwo (l+1) = 2 * powTwo l := by
    apply PNat.eq
    change 2^(l+1) = 2 * 2^l
    rw [pow_succ,mul_comm]
  rw [survival, hh]
  have hb : err (J (powTwo l)) A ≤ pm A (2*powTwo l) := code_upper_even _ _
  constructor <;> linarith [ht A (J (powTwo k)), ht (J (powTwo l)) A]

end Info.Scale
