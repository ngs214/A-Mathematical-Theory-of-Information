import Information.ExactCover
import Information.FirstInterval
import Information.ScoreLimits
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Info.Block
open Scale

theorem expected_misses (n m : ℕ) :
    (∑ d : Fin m → Y n, ((6:ℝ)^n - (covered d).card)) / Fintype.card (Fin m → Y n)
      = 6^n * (1-stepSize n)^m := by
  have count : ∑ d : Fin m → Y n, ((6:ℝ)^n - (covered d).card) = 6^n * (4^n - 2^n)^m := by
    have rowCount : ∀ d : Fin m → Y n, (6:ℝ)^n - (covered d).card =
        ∑ x : X n, if x ∉ covered d then (1:ℝ) else 0 := by
      intro d
      rw [sum_boole]
      have eq : (univ.filter fun x => x ∉ covered d) = univ \ covered d := by ext; simp
      rw [eq, card_sdiff (subset_univ _), Nat.cast_sub (card_le_univ _ |>.trans_eq card_univ.symm), card_univ, states]
      push_cast
      rfl
    simp_rw [rowCount]
    rw [sum_comm]
    simp only [sum_boole, miss, sum_const, card_univ, states, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) n)]
  have cd : Fintype.card (Fin m → Y n) = (4^n)^m := by simp [Fintype.card_fun,answers]
  have he : (4:ℝ)^n * (1-stepSize n) = 4^n - 2^n := by
    unfold stepSize
    rw [mul_sub, mul_one, ← mul_pow]
    norm_num
  rw [count,cd,← he,mul_pow,div_eq_iff (by positivity)]
  push_cast
  ring

theorem extra_limit (h : ℕ → ℕ) (hd : Tendsto h atTop atTop) :
    Tendsto (fun n => err (J (powTwo (n + h n))) (channel n)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hd)
  exact squeeze_zero (fun n => err_nn _ _) (fun n => (block_error n _).le.trans (high n (h n))) he

theorem both_ends (h : ℕ → ℕ) (hd : Tendsto h atTop atTop) :
    Tendsto (fun n => S n (2^(n-h n))) atTop (𝓝 0) ∧
    Tendsto (fun n => S n (2^(n+h n))) atTop (𝓝 1) ∧
    Tendsto stepSize atTop (𝓝 0) := by
  have t : Tendsto stepSize atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨squeeze_zero (fun _ => (unit _ _).1) (fun _ => low _ _) ?_,?_,t⟩
  · simpa only [Function.comp_def,zero_add] using t.add (t.comp hd)
  simpa only [block_error,sub_sub_cancel,sub_zero,powTwo] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (extra_limit h hd)

theorem both_rates : Ctx channel = 1 ∧ Csim channel = 1 := by
  have hd : Tendsto Score.shift atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    by_contra he
    have lt : Score.shift n < k := lt_of_not_ge he
    have a : (2:ℝ)^k ≤ n := by exact_mod_cast hn
    have b := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) lt.le
    have c := Score.shift_exp n
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  have hh : ∀ n, 2^n ≤ (powTwo n).val * 2^(Score.shift n) ∧ (powTwo n).val ≤ 2^(n+Score.shift n) :=
    fun n => ⟨Nat.le_mul_of_pos_right _ (by positivity),Nat.pow_le_pow_right (by decide) (by omega)⟩
  have eq := (equivalent Score.shift hd Score.shift_limit powTwo hh).2
  have hl : links powTwo = ref 1 := funext fun n => (ref_one n).symm
  rw [hl] at eq
  simpa using (reversible_rates channel (by norm_num : (0:ℝ) ≤ 1)).mp ⟨eq.2,eq.1⟩
end Info.Block
