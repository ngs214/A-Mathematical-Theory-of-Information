import Information.ScoreGuess
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Score

def linear : Shape (fun x => x) := ⟨rfl,rfl,fun _ _ _ _ h => h,continuousOn_id⟩
def square : Shape (fun x => x^2) := by
  refine ⟨by norm_num,by norm_num,?_,(continuous_id.pow 2).continuousOn⟩
  exact fun x hx y _ h => pow_le_pow_left₀ hx.1 h 2

def epsilon (n b : ℕ) : ℝ := 2*((b:ℝ)/n) + n^2/(2:ℝ)^b
def shift (n : ℕ) := ⌈3*Real.logb 2 (n+1:ℝ)⌉₊
def m1 (A : Chan) (n : ℕ) := mean A (X n)
def m2 (A : Chan) (n : ℕ) := mean A (fun k => X n k ^ 2)

theorem modulus {f : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |f x - f y| ≤ 2*|x-y|) {δ : ℝ} (hd : 0 ≤ δ) : omegaF f δ ≤ 2*δ := by
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,zero_le_one⟩,0,⟨le_rfl,zero_le_one⟩,by simpa using hd,rfl⟩
  rintro _ ⟨x,hx,y,hy,he,rfl⟩
  exact (h x hx y hy).trans (by linarith)
theorem lip1 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |x-y| ≤ 2*|x-y| :=
  fun x _ y _ => by linarith [abs_nonneg (x-y)]
theorem lip2 : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |x^2-y^2| ≤ 2*|x-y| := by
  intro x hx y hy
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1)]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2,hy.2]) (abs_nonneg _)

theorem moment_bound (A : Chan) {f : ℝ → ℝ} (hf : Shape f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x - f y| ≤ 2*|x-y|)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    mean A (fun k => f (X n k)) - f (endZ n)*S A hf n ∈ Set.Icc (0:ℝ) (epsilon n b) := by
  obtain ⟨hl,hu⟩ := score_transfer A hf hn hb
  refine ⟨hl,hu.trans (add_le_add (modulus h (by positivity)) ?_)⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := hf.unit (z_unit n (n^2))
  change f (endZ n) ∈ Set.Icc (0:ℝ) 1 at hp
  push_cast
  nlinarith [hp.1,hp.2,mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg (n:ℝ))]

theorem moments (A : Chan) {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    m1 A n - endZ n*S A linear n ∈ Set.Icc (0:ℝ) (epsilon n b) ∧
    m2 A n - endZ n^2*S A square n ∈ Set.Icc (0:ℝ) (epsilon n b) :=
  ⟨moment_bound A linear lip1 hn hb,moment_bound A square lip2 hn hb⟩

theorem end_limit : Tendsto endZ atTop (𝓝 1) := by
  have hu := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.sub hu
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold endZ z
  push_cast
  field_simp
  ring

theorem denom_pos {f : ℝ → ℝ} (hf : Shape f) : ∀ᶠ n in atTop, 0 < f (endZ n) := by
  have hl := hf.cont 1 (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hm := hl.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨end_limit,Eventually.of_forall fun n => z_unit n (n^2)⟩)
  rw [hf.one] at hm
  exact hm.eventually (lt_mem_nhds zero_lt_one)

theorem shift_pos {n : ℕ} (hn : 0 < n) : 0 < shift n :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.logb_pos (by norm_num)
    (by simp [hn])))
theorem shift_exp (n : ℕ) : (n+1:ℝ)^3 ≤ (2:ℝ)^shift n := by
  have hl := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (Nat.le_ceil (3*Real.logb 2 (n+1:ℝ)))
  rw [mul_comm,show (3:ℝ) = (↑(3:ℕ):ℝ) from by norm_num,Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity),Real.rpow_natCast] at hl
  simpa only [shift,Nat.cast_ofNat,mul_comm (3:ℝ)] using hl
end Info.Scale.Score
