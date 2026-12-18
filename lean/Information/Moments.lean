import Information.ScaleRankRates

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale
variable {M : ℕ+}

def codeLaw (A : Chan) (e : Fin M → A.X) : Law (Fin M × A.Y) :=
  ⟨fun a => (uniform M).p a.1 * (A.W (e a.1)).p a.2,
    fun _ => mul_nonneg ((uniform _).nonneg _) (Law.nonneg _ _),
    by rw [Fintype.sum_prod_type];simp [← mul_sum,Law.total]⟩

def moment (A : Chan) (n : ℕ) (e : Fin M → A.X) (t : ℝ) :=
  avg (codeLaw A e) fun a => (2:ℝ)^(t*Z A n e a.1 a.2)

def objective (A : Chan) (n : ℕ) (e : Fin M → A.X) (t : ℝ) :=
  if t = 0 then avg (codeLaw A e) fun a => Z A n e a.1 a.2
  else bits (moment A n e t) / t

def Gamma (A : Chan) (K t : ℝ) (n : ℕ) :=
  peak (fun e : Fin (words K n) → A.X => objective A n e t)

theorem Gamma_max (A : Chan) (K t : ℝ) (n : ℕ) :
    (∃ e : Fin (words K n) → A.X, Gamma A K t n = objective A n e t) ∧
    ∀ e : Fin (words K n) → A.X, objective A n e t ≤ Gamma A K t n :=
  ⟨at_peak _,le_peak _⟩

theorem moment_pos (A : Chan) (n : ℕ) (e : Fin M → A.X) (t : ℝ) :
    0 < moment A n e t := by
  obtain ⟨a,ha⟩ := positive (codeLaw A e)
  exact sum_pos' (fun b _ => mul_nonneg (Law.nonneg _ _) (by positivity))
    ⟨a,mem_univ _,mul_pos ha (by positivity)⟩

theorem moment_eq (A : Chan) (n : ℕ) (e : Fin M → A.X) {t : ℝ} (ht : t ≠ 0) :
    (2:ℝ)^(t * objective A n e t) = moment A n e t := by
  rw [objective,if_neg ht,mul_div_cancel₀ _ ht,bits]
  exact Real.rpow_logb (by norm_num) (by norm_num) (moment_pos _ _ _ _)

theorem rate_avg (A : Chan) (n : ℕ) (e : Fin M → A.X) (r : ℝ) :
    atRate A n e r = avg (codeLaw A e)
      (fun a => if r ≤ Z A n e a.1 a.2 then 1 else 0) := by
  simp only [atRate,Law.mass,sum_filter,avg,codeLaw,Fintype.sum_prod_type,
    mul_sum,mul_ite,mul_one,mul_zero]

theorem threshold_max (A : Chan) (K r : ℝ) (n : ℕ) :
    (∃ e : Fin (words K n) → A.X, threshold A K r n = atRate A n e r) ∧
    ∀ e : Fin (words K n) → A.X, atRate A n e r ≤ threshold A K r n :=
  ⟨at_peak _,le_peak _⟩

def Kround (K : ℝ) (n : ℕ) := (⌈(n:ℝ)*K⌉₊ : ℝ)/n
theorem Kround_limit {K : ℝ} (h : 0 ≤ K) : Tendsto (Kround K) atTop (𝓝 K) := by
  have he : rate (words K) = Kround K := by
    funext n
    rw [rate,words,powTwo_bits,Kround]
  rw [← he]
  exact words_rate h

theorem obj_range (A : Chan) (K t : ℝ) (n : ℕ) (e : Fin (words K n) → A.X) :
    objective A n e t ∈ Set.Icc (0:ℝ) (Kround K n) := by
  by_cases ht : t = 0
  · simp only [objective,if_pos ht]
    constructor
    · exact sum_nonneg fun a _ => mul_nonneg (Law.nonneg _ _) (Z_bound A K n e _ _).1
    · exact Law.avg_le _ _ fun a => (Z_bound A K n e _ _).2
  have cmp (c : ℝ) (h : ∀ i y, c ≤ t*Z A n e i y) : c ≤ t*objective A n e t := by
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), moment_eq _ _ _ ht]
    rw [← avg_const (codeLaw A e) ((2:ℝ)^c)]
    exact avg_mono _ fun a _ => Real.rpow_le_rpow_of_exponent_le (by norm_num) (h _ _)
  have upper (c : ℝ) (h : ∀ i y, t*Z A n e i y ≤ c) : t*objective A n e t ≤ c := by
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),moment_eq _ _ _ ht]
    exact Law.avg_le _ _ fun a => Real.rpow_le_rpow_of_exponent_le (by norm_num) (h _ _)
  rcases lt_or_gt_of_ne ht with h|h
  · exact ⟨nonneg_of_mul_nonpos_right (upper 0 fun i y =>
        mul_nonpos_of_nonpos_of_nonneg h.le (Z_bound A K n e i y).1) h,
      by
        have hu := cmp (t*Kround K n) (fun i y => mul_le_mul_of_nonpos_left (Z_bound A K n e i y).2 h.le)
        by_contra! hh
        exact not_lt_of_ge hu (mul_lt_mul_of_neg_left hh h)⟩
  · exact ⟨nonneg_of_mul_nonneg_right (cmp 0 fun i y =>
        mul_nonneg h.le (Z_bound A K n e i y).1) h,
      le_of_mul_le_mul_left (upper _ fun i y =>
        mul_le_mul_of_nonneg_left (Z_bound A K n e i y).2 h.le) h⟩

theorem Gamma_range (A : Chan) (K t : ℝ) (n : ℕ) :
    Gamma A K t n ∈ Set.Icc (0:ℝ) (Kround K n) := by
  obtain ⟨e,he⟩ := (Gamma_max A K t n).1
  rw [he];exact obj_range _ _ _ _ _
end Info.Scale
