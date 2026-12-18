import Information.ScaleListBound

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

variable {M : ℕ+}
def words (K : ℝ) (n : ℕ) := powTwo ⌈(n:ℝ)*K⌉₊
def frac (n : ℕ) (r : ℝ) := ((2:ℝ)^((n:ℝ)*r))⁻¹
def len (M : ℕ+) (n : ℕ) (r : ℝ) := ⌊M.val * frac n r⌋₊
def G (A : Chan) (e : Fin M → A.X) (i : Fin M) (y : A.Y) :=
  (ord (col A e y) i).val + 1
def Z (A : Chan) (n : ℕ) (e : Fin M → A.X) (i : Fin M) (y : A.Y) :=
  bits ((M.val:ℝ) / G A e i y) / n

def atRate (A : Chan) (n : ℕ) (e : Fin M → A.X) (r : ℝ) :=
  ∑ i, (uniform M).p i * (A.W (e i)).mass (univ.filter fun y => r ≤ Z A n e i y)

def threshold (A : Chan) (K r : ℝ) (n : ℕ) :=
  peak (fun e : Fin (words K n) → A.X => atRate A n e r)

theorem G_bound (A : Chan) (e : Fin M → A.X) (i : Fin M) (y : A.Y) :
    1 ≤ G A e i y ∧ G A e i y ≤ M.val :=
  ⟨Nat.succ_pos _, (ord (col A e y) i).isLt⟩

theorem Z_bound (A : Chan) (K : ℝ) (n : ℕ) (e : Fin (words K n) → A.X)
    (i : Fin (words K n)) (y : A.Y) :
    Z A n e i y ∈ Set.Icc 0 ((⌈(n:ℝ)*K⌉₊ : ℝ)/n) := by
  let M := words K n
  have hg := G_bound A e i y
  have hp : 0 < (G A e i y : ℝ) := Nat.cast_pos.mpr hg.1
  have hq : 0 < (M.val : ℝ) := Nat.cast_pos.mpr M.pos
  have hl : (1:ℝ) ≤ M.val / (G A e i y : ℝ) := (one_le_div hp).mpr (Nat.cast_le.mpr hg.2)
  have hu : (M.val:ℝ) / G A e i y ≤ (M.val:ℝ) :=
    div_le_self hq.le (Nat.one_le_cast.mpr hg.1)
  constructor
  · exact div_nonneg (Real.logb_nonneg (by norm_num) hl) (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (div_pos hq hp) hu).trans_eq
      (powTwo_bits _)

theorem Z_iff (A : Chan) {n : ℕ} (hn : 0 < n) (r : ℝ)
    (e : Fin M → A.X) (i : Fin M) (y : A.Y) :
    r ≤ Z A n e i y ↔ i ∈ keep A e (len M n r) y := by
  have hp : 0 < (G A e i y : ℝ) := Nat.cast_pos.mpr (G_bound A e i y).1
  have hq : 0 < (M.val : ℝ) := Nat.cast_pos.mpr M.pos
  have ht : 0 < (2:ℝ)^((n:ℝ)*r) := by positivity
  rw [Z, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm r, bits,
    Real.le_logb_iff_rpow_le (by norm_num) (div_pos hq hp), le_div_iff₀ hp,mul_comm]
  have he : i ∈ keep A e (len M n r) y ↔ G A e i y ≤ len M n r := by
    simp only [keep,first,mem_filter,mem_univ,true_and]
    rfl
  rw [he,len,frac,← div_eq_mul_inv,Nat.le_floor_iff (div_pos hq ht).le,le_div_iff₀ ht]

theorem threshold_eq (A : Chan) {n : ℕ} (hn : 0 < n) (K r : ℝ) :
    threshold A K r n = lists A (words K n) (len (words K n) n r) := by
  unfold threshold lists
  congr 1
  funext e
  simp only [atRate,listHit, Law.mass, sum_filter, Z_iff A hn,uniform,mul_sum,
    mul_ite,mul_zero,div_eq_mul_inv,← mul_sum]
  rw [sum_comm]
  simp only [col,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,mul_comm]

theorem frac_pos (n : ℕ) (r : ℝ) : 0 < frac n r := by unfold frac; positivity
theorem frac_one (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : frac n r ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two (by positivity))

theorem frac_len (M : ℕ+) (n : ℕ) (r : ℝ) :
    (len M n r : ℝ) / M.val ≤ frac n r := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr M.pos),mul_comm]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (frac_pos _ _).le)

theorem rank_lower (A : Chan) {n : ℕ} (hn : 0 < n) {K r : ℝ} (hr : r ≤ K) :
    pm A (words r n) ≤ threshold A K r n := by
  rw [threshold_eq _ hn]
  let d := 2^(⌈(n:ℝ)*K⌉₊ - ⌈(n:ℝ)*r⌉₊)
  have hM : (words K n).val = (words r n).val*d := by
    unfold words powTwo
    dsimp [d]
    rw [← pow_add, Nat.add_sub_of_le
      (Nat.ceil_mono (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))]
  apply replicate _ _ _ _ _ hM
  apply Nat.le_floor
  rw [frac,← div_eq_mul_inv,le_div_iff₀ (by positivity),hM,Nat.cast_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold words powTwo
  dsimp
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)

theorem rank_four (A : Chan) {n : ℕ} (hn : 0 < n) {K r : ℝ} (hr : 0 < r) (hk : r ≤ K)
    (l N : ℕ+) :
    pm A (words r n) ≤ threshold A K r n ∧
    threshold A K r n - ((l.val:ℝ)-1)*frac n r ≤ pm A l ∧
    simErr A (powTwo (⌈(n:ℝ)*r⌉₊ - 1)) ≤ pm A (words r n) ∧
    threshold A K r n ≤ simErr A N + N.val * frac n r := by
  refine ⟨rank_lower A hn hk,?_,?_,?_⟩
  · rw [threshold_eq _ hn]
    let M := words K n
    have he : len M n r ≤ M.val := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      exact (div_le_one (Nat.cast_pos.mpr M.pos)).mp ((frac_len M n r).trans (frac_one n hr.le))
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (frac_len M n r)
      (sub_nonneg.mpr (Nat.one_le_cast.mpr l.pos))) _).trans (lists_single A M l _ he)
  · have hp : 0 < ⌈(n:ℝ)*r⌉₊ := Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hr)
    have he : words r n = 2 * powTwo (⌈(n:ℝ)*r⌉₊ - 1) := by
      apply PNat.eq
      change 2^⌈(n:ℝ)*r⌉₊ = 2*2^(⌈(n:ℝ)*r⌉₊-1)
      rw [mul_comm (2:ℕ),← pow_succ,Nat.sub_add_cancel hp]
    rw [he]
    exact code_upper_even _ _
  · rw [threshold_eq _ hn]
    exact (lists_sim A _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (frac_len _ _ _) (Nat.cast_nonneg _)))

end Info.Scale
