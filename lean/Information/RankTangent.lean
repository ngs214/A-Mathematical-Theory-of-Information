import Information.RankPower

/-! A signed tangent inequality avoids changing any quantifiers when r crosses zero. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I : Type} [Fintype I] {N d : ℕ} {r : ℝ}

lemma tangent_strict (hr : -1 < r) (hne : r ≠ 0) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    r * (1 - r * (x - 1)) < r * x^(-r) := by
  rcases lt_or_gt_of_ne hne with h|h
  · apply mul_lt_mul_of_neg_left _ h
    let y := x^(-r)
    have hy : 0 < y := by unfold y; positivity
    have he : 1 / y ≠ 1 := by
      intro e
      have ey : y = 1 := (div_eq_one_iff_eq hy.ne').mp e |>.symm
      have hl : log y = 0 := by rw [ey, log_one]
      unfold y at hl
      rw [log_rpow hx] at hl
      have hz := (mul_eq_zero.mp hl).resolve_left (neg_ne_zero.mpr hne)
      apply hx1
      simpa [exp_log hx] using congrArg exp hz
    have h1 := log_lt_sub_one_of_pos (div_pos one_pos hy) he
    have h2 := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div one_ne_zero hy.ne', log_one] at h1
    rw [log_div hx.ne' hy.ne'] at h2
    have ht : log y = -r * log x := log_rpow hx _
    have a := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1+r)
    have b := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ -r)
    have key : 0 < (1+r)*(1/y - 1) + -r*(x/y - 1) := by
      rw [ht] at a b
      linarith
    field_simp at key
    change y < _
    linarith
  · apply mul_lt_mul_of_pos_left _ h
    have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hx hx1) h
    rw [rpow_def_of_pos hx]
    linarith [add_one_le_exp (log x * -r)]

lemma tangent (hr : -1 < r) (hne : r ≠ 0) {x : ℝ} (hx : 0 < x) :
    r * (1 - r * (x - 1)) ≤ r * x^(-r) := by
  by_cases h : x = 1
  · simp [h]
  · exact (tangent_strict hr hne hx h).le

lemma signed_decreasing (hne : r ≠ 0) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    r * y^(-r) ≤ r * x^(-r) := by
  rcases lt_or_gt_of_ne hne with e|e
  · exact mul_le_mul_of_nonpos_left (rpow_le_rpow hx.le h (by linarith)) e.le
  · exact mul_le_mul_of_nonneg_left ((rpow_le_rpow_iff_of_neg (hx.trans_le h) hx
      (show -r < 0 by linarith)).mpr h) e.le

lemma signed_mean (p : Law I) (hr : -1 < r) (hne : r ≠ 0) (f : I → ℝ)
    (hf : ∀ i, 1 ≤ f i) {c : ℝ} (hc : p.mean f ≤ c) :
    r*c^(-r) ≤ r*p.mean (fun i => (f i)^(-r)) ∧ r*p.mean (fun i => (f i)^(-r)) ≤ r := by
  have hp : ∀ i, 0 < f i := fun i => one_pos.trans_le (hf i)
  let m := p.mean f
  have hm : 0 < m := p.mean_pos hp
  constructor
  · refine (signed_decreasing hne hm hc).trans ?_
    have key := p.mean_mono (fun i => tangent hr hne (div_pos (hp i) hm))
    simp_rw [fun i => div_rpow (hp i).le hm.le] at key
    rw [Law.mean_smul, Law.mean_sub, Law.mean_const, Law.mean_smul, Law.mean_sub,
      Law.mean_div, Law.mean_const, Law.mean_smul, Law.mean_div] at key
    change r * (1-r*(m/m-1)) ≤ _ at key
    rw [div_self hm.ne', sub_self, mul_zero, sub_zero, mul_one, ← mul_div_assoc,
      le_div_iff₀ (by positivity)] at key
    exact key
  · have key := p.mean_mono (fun i => signed_decreasing hne one_pos (hf i))
    rw [Law.mean_smul, Law.mean_const, one_rpow, mul_one] at key
    exact key

lemma row_two_sided (a : Law I) (hn : 0 < N) (hr : -1 < r) (hne : r ≠ 0)
    (hd : Fintype.card I ≤ d) (s : Sorted (priority (share a r) N)) :
    let y := moment (a.pair (z hn r)) s.rank r / moment (z hn r) idx r
    r * (h (d*N) / h N)^(-r) * V a r ≤ r * y ∧ r * y ≤ r * V a r := by
  let q := share a r
  have hc : (q.pair (aux hn)).mean (fac q s) ≤ h (d*N) / h N := by
    rw [fac_mean]
    exact div_le_div_of_nonneg_right (h_mono (Nat.mul_le_mul_right N hd)) (h_pos hn).le
  obtain ⟨lo,hi⟩ := signed_mean _ hr hne _ (fac_one q s) hc
  dsimp only
  rw [moment_ratio a hn hr, mul_left_comm r]
  constructor
  · rw [mul_comm _ (V a r)]
    exact mul_le_mul_of_nonneg_left lo (V_pos a r).le
  · rw [mul_comm r (V a r)]
    exact mul_le_mul_of_nonneg_left hi (V_pos a r).le

end Info.Rank
