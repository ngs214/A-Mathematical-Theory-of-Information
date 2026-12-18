import Information.ScaleRotated

/-! Exact finite identities in the coding proof of comparisons.tex:254–263. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Scale

def binomialMass (n : ℕ) (u : ℝ) (j : ℕ) :=
  u^j*(1-u)^(n-j)*(n.choose j:ℝ)

theorem binomial_total (n : ℕ) (u : ℝ) :
    ∑ j ∈ range (n+1), binomialMass n u j = 1 := by
  rw [show (1:ℝ) = (u+(1-u))^n by simp,add_pow]
  rfl

def markedExpectation (n : ℕ) (u : ℝ) :=
  ∑ j ∈ range (n+1), binomialMass n u j / (j+1:ℝ)

theorem reciprocal_binomial (n : ℕ) (u : ℝ) :
    markedExpectation n u = geom (1-u) (n+1) / ((n:ℝ)+1) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  by_cases hu : u = 0
  · subst u
    rw [markedExpectation,sum_eq_single 0]
    · simp [binomialMass,geom,hn]
    · intro j _ hj
      simp [binomialMass,zero_pow hj]
    · simp
  apply (eq_div_iff hn).mpr
  apply mul_right_cancel₀ hu
  have he := binomial_total (n+1) u
  rw [sum_range_succ',show binomialMass (n+1) u 0 = (1-u)^(n+1) by simp [binomialMass]] at he
  have hg := geom_mul (1-u) (n+1)
  rw [sub_sub_cancel] at hg
  rw [hg,← eq_sub_of_add_eq he,markedExpectation,sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hc : ((n:ℝ)+1)*(n.choose j:ℝ) = ((n+1).choose (j+1):ℝ)*((j:ℝ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq n j
  rw [binomialMass,binomialMass,pow_succ,Nat.add_sub_add_right]
  have hz : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination u^j * (1-u)^(n-j) * u * hc

theorem marked_mono (n : ℕ) {u v : ℝ} (hu : u ≤ v) (hv : v ≤ 1) :
    markedExpectation n v ≤ markedExpectation n u := by
  rw [reciprocal_binomial,reciprocal_binomial]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left hu _) _

theorem average_marked (A : Chan) (D : Task A.X A.Y) (hu : blind A D ≤ 1) (n : ℕ) :
    dot D.matrix A.W * markedExpectation n (blind A D) ≤ pm A ⟨n+1,Nat.succ_pos n⟩ := by
  let m : ℕ+ := ⟨n+1,Nat.succ_pos n⟩
  obtain ⟨e,d,he⟩ := greedy A D hu m
  apply le_trans _ ((pm_best A m).2 e d)
  rw [reciprocal_binomial,← mul_div_assoc,show (n:ℝ)+1 = (m.val:ℝ) by simp [m]]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem ln_jensen {x y s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : s+t = 1) : s*log x + t*log y ≤ log (s*x+t*y) := by
  let z := s*x+t*y
  have hz : 0 < z := by
    rcases hs.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      simp [z,← h,he,hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)
  have h1 := log_le_sub_one_of_pos (div_pos hx hz)
  have h2 := log_le_sub_one_of_pos (div_pos hy hz)
  rw [log_div hx.ne' hz.ne'] at h1
  rw [log_div hy.ne' hz.ne'] at h2
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)
  have h4 : s*(x/z-1)+t*(y/z-1) = 0 := by
    rw [mul_sub,mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
    have hh : s*x/z + t*y/z = 1 := by rw [← add_div];exact div_self hz.ne'
    linarith
  rw [h4] at h3
  change _ ≤ log z
  linarith [congrArg (fun w => w*log z) he]

def markBound (a : ℝ) (n : ℕ) (u : ℝ) := (a^n+geom a n*u)*(1-u)^n

theorem mark_ends (a : ℝ) (n : ℕ) :
    markBound a n 0 = a^n ∧ markBound a n (1-a) = a^n := by
  simp [markBound,geom_mul]

theorem mark_log_concave {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ConcaveOn ℝ (Set.Icc 0 (1-a)) (fun u => bits (markBound a n u)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy s t hs ht he
  simp only [smul_eq_mul]
  have hv (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1-a)) :
      0 < a^n+geom a n*u ∧ 0 < 1-u := by
    have hg : 0 ≤ geom a n := sum_nonneg fun _ _ => pow_nonneg ha.le _
    exact ⟨add_pos_of_pos_of_nonneg (pow_pos ha _) (mul_nonneg hg hu.1),by linarith [hu.2]⟩
  have hw : s*x+t*y ∈ Set.Icc 0 (1-a) := convex_Icc (0:ℝ) (1-a) hx hy hs ht he
  have hf (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (1-a)) :
      bits (markBound a n u) = (log (a^n+geom a n*u) + n*log (1-u)) / log 2 := by
    rw [bits,logb,markBound,log_mul (hv u hu).1.ne' (pow_pos (hv u hu).2 _).ne',log_pow]
  have h1 := ln_jensen (hv x hx).1 (hv y hy).1 hs ht he
  have h2 := ln_jensen (hv x hx).2 (hv y hy).2 hs ht he
  rw [show s*(a^n+geom a n*x) + t*(a^n+geom a n*y) = a^n+geom a n*(s*x+t*y) by
    linear_combination a^n * he] at h1
  rw [show s*(1-x)+t*(1-y) = 1-(s*x+t*y) by linarith] at h2
  rw [hf x hx,hf y hy,hf _ hw,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (log_pos one_lt_two).le
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]

end Info.Scale
