import Information.RankInterpolation

/-! T3, exact range. A signed test linear in both optimized moments
    allows the intermediate value theorem without evaluating logs at zero. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {J Y : Type} [Fintype J] [Fintype Y] {r v : ℝ}
variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

lemma compare_signed (b : Law J) (r v : ℝ) :
    cmp P A b (fun x => r * x^r) (2^(v*r)) 0 =
      moment b (G b) r * (r * ratio P A b r - r * 2^(v*r)) := by
  unfold cmp ratio
  simp only [Law.mean_smul, Law.mean_div, sub_zero]
  have hp := moment_pos b r
  change r * P.mean (fun y => moment ((A y).pair b) (G ((A y).pair b)) r) -
    (2:ℝ)^(v*r) * (r * moment b (G b) r) = _
  field_simp
  ring

lemma log_const (v : ℝ) (hr : r ≠ 0) : logb 2 ((2:ℝ)^(v*r)) / r = v := by
  rw [logb_rpow (by norm_num) (by norm_num), mul_div_cancel_right₀ _ hr]

lemma attainable (b : Law J) (hlo : condCost P A r < v) (hhi : v < increment P A b r) :
    v ∈ increments P A r := by
  by_cases hr : r = 0
  · subst r
    simp only [condCost, increment, C, if_true] at hlo hhi
    have h0 : P.mean (fun y => (A y).mean (fun i => logb 2 (G (A y) i))) -
        1 * logb 2 1 - v < 0 := by simp [sub_neg.mpr hlo]
    have h1 : 0 ≤ cmp P A b (logb 2) 1 v := by
      rw [cmp, one_mul]
      exact sub_nonneg.mpr hhi.le
    obtain ⟨b',hb'⟩ := interpolate P A b log_mono zero_le_one h0 h1
    rw [cmp, one_mul, sub_eq_zero] at hb'
    exact ⟨J,inferInstance,b',by simpa [increment, condCost, C] using hb'.symm⟩
  let m := P.mean (fun y => moment (A y) (G (A y)) r)
  have hm : 0 < m := P.mean_pos (fun y => moment_pos (A y) r)
  have h0 : r*m < r*(2:ℝ)^(v*r) := by
    by_contra! e
    have he := signed_log_le hr (by positivity) hm e
    rw [log_const _ hr] at he
    rw [condCost, if_neg hr] at hlo
    exact hlo.not_le he
  have h1 : 0 ≤ cmp P A b (fun x => r*x^r) (2^(v*r)) 0 := by
    rw [compare_signed]
    refine mul_nonneg (moment_pos b r).le (sub_nonneg.mpr ?_)
    apply le_of_not_gt
    intro e
    have he := signed_log_le hr (ratio_pos P A b r) (by positivity : (0:ℝ)<2^(v*r)) e.le
    rw [log_const _ hr] at he
    rw [increment_nonzero _ _ _ hr] at hhi
    exact hhi.not_le he
  have h2 : P.mean (fun y => (A y).mean (fun i => r * (G (A y) i)^r)) -
      (2:ℝ)^(v*r) * (r * (1:ℝ)^r) - 0 < 0 := by
    simp only [Law.mean_smul, one_rpow, mul_one, sub_zero, sub_neg]
    rw [mul_comm ((2:ℝ)^(v*r))]
    exact h0
  obtain ⟨b',hb'⟩ := interpolate P A b (signed_pow_mono r) (by positivity) h2 h1
  rw [compare_signed] at hb'
  have he := mul_left_cancel₀ hr
    (sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left (moment_pos b' r).ne'))
  exact ⟨J,inferInstance,b',by rw [increment_nonzero _ _ _ hr, he, log_const _ hr]⟩

theorem increments_range (r : ℝ) (y : Y) (hd : 1 < Fintype.card (F y)) :
    increments P A r = Set.Ico (condCost P A r) (U P A r) := by
  ext v
  constructor
  · rintro ⟨J,fJ,b,rfl⟩
    exact ⟨min_increment P A b r,strict_increment P A b r y hd⟩
  · rintro ⟨hl,hv⟩
    rcases hl.eq_or_lt with rfl|hl
    · exact (increments_min P A r).1
    rw [all_order_sup] at hv
    obtain ⟨n,hn⟩ := ((all_order_lim P A r).eventually (lt_mem_nhds hv)).exists
    exact attainable P A (extremizer (Nat.succ_pos n) r) hl hn

end Info.Rank
