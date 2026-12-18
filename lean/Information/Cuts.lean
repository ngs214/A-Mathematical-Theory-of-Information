import Information.Moments
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

theorem avg_linear {X : Type} [Fintype X] (p : Law X) (f : X → ℝ) (a b : ℝ) :
    avg p (fun x => a + b*f x) = a + b*avg p f := by
  unfold avg
  simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

variable {t : ℝ}

theorem cut_positive (A : Chan) (K r : ℝ) (n : ℕ) (ht : 0 < t)
    (e : Fin (words K n) → A.X) :
    (2:ℝ)^(t*r) * atRate A n e r ≤ moment A n e t ∧
    moment A n e t ≤ 2^(t*r) + 2^(t*Kround K n) * atRate A n e r := by
  rw [rate_avg]
  constructor
  · conv_lhs => rw [← zero_add ((2:ℝ)^(t*r)*_),← avg_linear]
    apply avg_mono
    rintro ⟨i,y⟩ _
    dsimp only
    split
    · next h =>
      rw [mul_one,zero_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h ht.le)
    · simp; positivity
  · rw [← avg_linear]
    apply avg_mono
    rintro ⟨i,y⟩ _
    dsimp only
    split
    · rw [mul_one]
      apply le_add_of_nonneg_of_le (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Z_bound A K n e i y).2 ht.le)
    · next h =>
      rw [mul_zero,add_zero]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.le)

theorem cut_negative (A : Chan) (K r : ℝ) (n : ℕ) (ht : 0 < t)
    (e : Fin (words K n) → A.X) :
    (2:ℝ)^(-t*r) * (1-atRate A n e r) ≤ moment A n e (-t) ∧
    moment A n e (-t) ≤ 2^(-t*r) + (1-atRate A n e r) := by
  rw [rate_avg]
  constructor
  · rw [mul_sub,mul_one,sub_eq_add_neg,← neg_mul,← avg_linear]
    apply avg_mono
    rintro ⟨i,y⟩ _
    dsimp only
    split
    · rw [mul_one,add_neg_cancel]; positivity
    · next h =>
      rw [mul_zero,add_zero]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr ht.le))
  · rw [← add_sub_assoc,sub_eq_add_neg,← neg_one_mul (avg _ _),← avg_linear]
    apply avg_mono
    rintro ⟨i,y⟩ _
    dsimp only
    split
    · next h =>
      rw [mul_one,add_assoc,add_neg_cancel,add_zero]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht.le))
    · rw [mul_zero,add_zero]
      apply le_add_of_nonneg_of_le (by positivity)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Z_bound A K n e i y).1)

theorem positive_cut (A : Chan) (K r : ℝ) (n : ℕ) (ht : 0 < t) :
    (2:ℝ)^(t*r) * threshold A K r n ≤ 2^(t*Gamma A K t n) ∧
    (2:ℝ)^(t*Gamma A K t n) ≤ 2^(t*r) + 2^(t*Kround K n) * threshold A K r n := by
  obtain ⟨g,hg⟩ := (Gamma_max A K t n).1
  obtain ⟨f,hf⟩ := (threshold_max A K r n).1
  constructor
  · rw [hf]
    apply (cut_positive A K r n ht f).1.trans
    rw [← moment_eq _ _ _ ht.ne']
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left ((Gamma_max A K t n).2 f) ht.le)
  · rw [hg,moment_eq _ _ _ ht.ne']
    exact (cut_positive A K r n ht g).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((threshold_max A K r n).2 g) (by positivity)))

theorem negative_cut (A : Chan) (K r : ℝ) (n : ℕ) (ht : 0 < t) :
    (2:ℝ)^(-t*r) * (1-threshold A K r n) ≤ 2^(-t*Gamma A K (-t) n) ∧
    (2:ℝ)^(-t*Gamma A K (-t) n) ≤ 2^(-t*r) + (1-threshold A K r n) := by
  obtain ⟨g,hg⟩ := (Gamma_max A K (-t) n).1
  obtain ⟨f,hf⟩ := (threshold_max A K r n).1
  constructor
  · rw [hg,moment_eq _ _ _ (neg_ne_zero.mpr ht.ne')]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ((threshold_max A K r n).2 g))
      (by positivity)).trans (cut_negative A K r n ht g).1
  · rw [hf]
    apply le_trans _ (cut_negative A K r n ht f).2
    rw [← moment_eq _ _ _ (neg_ne_zero.mpr ht.ne')]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left ((Gamma_max A K (-t) n).2 f) (neg_nonpos.mpr ht.le))
end Info.Scale
