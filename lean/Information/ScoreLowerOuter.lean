import Information.ScoreLowerBranch
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

theorem ref_mono {r s : ℝ} (h : r ≤ s) (n : ℕ) : ref r n ≤ ref s n := by
  apply (J_ord _ _).mpr
  change 2^⌊n*r⌋₊ ≤ 2^⌊n*s⌋₊
  exact Nat.pow_le_pow_right (by decide) (Nat.floor_mono
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))

theorem below_link {r s : ℝ} (h : r ≤ s) (n : ℕ) :
    pm (ref s n) (labels r n) = 1 := by
  have k := (err_zero _ _).mpr (ref_mono h n)
  change loss 1 (ref s n).W (J (labels r n)).W = 0 at k
  rw [pm_loss] at k
  exact (sub_eq_zero.mp k).symm

theorem prob_one (A : Chan) (S : Set ℕ) : prob A S ≤ 1 := by
  refine (prob_mono A (Set.subset_univ S)).trans_eq ?_
  simpa [prob] using (law_total A).tsum_eq

namespace Score

variable {r : ℝ}

/-- On the outer mixture, the law of L/n lies outside the open middle
    interval with asymptotic probability one, uniformly over the weights. -/
theorem outer_lower (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ q : ℝ, ∀ hq : q ∈ Set.Icc (0:ℝ) 1,
    1 - ((labels 0 n).val:ℝ) / (labels (r/2) n).val ≤
      prob (random q hq (ref 0 n) (ref (2*r) n))
        {i | r/2 ≤ |(i:ℝ) / n - r|} := by
  have h1 : r/2 ≤ 7*r/4 := by linarith
  have h2 : 7*r/4 ≤ 2*r := by linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (rate_labels (show 0 ≤ 7*r/4 by linarith)).eventually
      (lt_mem_nhds (show 3*r/2 < 7*r/4 by linarith))] with n hn hl
  intro q hq
  let k := ⌊n*(r/2)⌋₊
  let l := ⌊n*(7*r/4)⌋₊
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : k ≤ l := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 hp.le)
  have hh : (k:ℝ)/n ≤ r/2 := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact Nat.floor_le (by positivity))
  rw [rate_floor] at hl
  let B := random q hq (ref 0 n) (ref (2*r) n)
  refine le_trans (b := prob B {i | i < k ∨ l ≤ i}) ?_ (prob_mono _ ?_)
  · rw [outside B _ _ he]
    change _ ≤ 1 - pm B (labels (r/2) n) + pm B (labels (7*r/4) n)
    unfold B
    rw [random_pm,random_pm,below_link h2 n,below_link (h1.trans h2) n]
    have hk := pm_count (ref 0 n) (labels (r/2) n)
    have hcard : Fintype.card (ref 0 n).Y = (labels 0 n).val := Fintype.card_fin _
    rw [hcard] at hk
    have he' := mul_le_of_le_one_left (pm_unit (ref 0 n) (labels (r/2) n)).1
      (sub_le_self 1 hq.1)
    linarith [mul_nonneg (sub_nonneg.mpr hq.2) (pm_unit (ref 0 n) (labels (7*r/4) n)).1]
  · intro i hi
    change r/2 ≤ |(i:ℝ) / n - r|
    apply le_abs.mpr
    rcases hi with hi|hi
    · right
      have hv := div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hi) hp
      linarith
    · left
      have hv := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hp.le
      change 3*r/2 < (l:ℝ)/n at hl
      linarith

theorem outer_limit (hr : 0 < r) (q : ℕ → ℝ) (hq : ∀ n, q n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => prob (random (q n) (hq n) (ref 0 n) (ref (2*r) n))
      {i | r/2 ≤ |(i:ℝ) / n - r|}) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (ratio_zero (rate_labels (le_refl (0:ℝ))) (rate_labels (half_pos hr).le) (half_pos hr))
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((outer_lower hr).mono fun n he => he (q n) (hq n)) (Eventually.of_forall fun _ => prob_one _ _)

end Score
end Info.Scale
