import Information.RankRange

/-! Equality in L3, reduced to the constancy of a rank defect. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Y : Type} [Fintype I] [Fintype Y] {r : ℝ} {N d : ℕ}

lemma Law.mean_eq_iff (p : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    p.mean f = p.mean g ↔ ∀ i, f i = g i := by
  refine ⟨fun e i => ?_,fun e => congrArg p.mean (funext e)⟩
  exact (h i).eq_or_lt.resolve_right fun hlt => (p.mean_strict h i hlt).ne e

lemma signed_eq_iff (p : Law I) (hr : -1 < r) (hne : r ≠ 0) (f : I → ℝ)
    (hf : ∀ i, 1 ≤ f i) {c : ℝ} (hc : p.mean f ≤ c) :
    r*c^(-r) = r*p.mean (fun i => (f i)^(-r)) ↔ ∀ i, f i = c := by
  have hp : ∀ i, 0 < f i := fun i => one_pos.trans_le (hf i)
  have hm := (p.mean_pos hp).trans_le hc
  constructor
  · intro he i
    by_contra h
    have key := p.mean_strict (fun j => tangent hr hne (div_pos (hp j) hm)) i
      (tangent_strict hr hne (div_pos (hp i) hm) (mt (div_eq_one_iff_eq hm.ne').mp h))
    simp_rw [fun j => div_rpow (hp j).le hm.le] at key
    rw [Law.mean_smul, Law.mean_sub, Law.mean_const, Law.mean_smul, Law.mean_sub,
      Law.mean_div, Law.mean_const, Law.mean_smul, Law.mean_div, ← mul_div_assoc, ← he,
      mul_div_cancel_right₀ _ (by positivity)] at key
    have hw := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r)
      (sub_nonpos.mpr ((div_le_one hm).mpr hc))
    linarith
  · intro h
    simp [h, Law.mean_const]

lemma log_eq_iff (p : Law I) (f : I → ℝ) (hf : ∀ i, 1 ≤ f i)
    {c : ℝ} (hc : p.mean f ≤ c) :
    p.mean (fun i => logb 2 (f i)) = logb 2 c ↔ ∀ i, f i = c := by
  have hp : ∀ i, 0 < f i := fun i => one_pos.trans_le (hf i)
  have hm := (p.mean_pos hp).trans_le hc
  constructor
  · intro he i
    by_contra h
    have key := p.mean_strict (fun j => log_le_sub_one_of_pos (div_pos (hp j) hm)) i
      (log_lt_sub_one_of_pos (div_pos (hp i) hm) (mt (div_eq_one_iff_eq hm.ne').mp h))
    simp_rw [fun j => log_div (hp j).ne' hm.ne'] at key
    rw [Law.mean_sub, Law.mean_const, Law.mean_sub, Law.mean_div, Law.mean_const] at key
    simp only [logb, Law.mean_div] at he
    rw [(div_left_inj' (log_pos (by norm_num : (1:ℝ)<2)).ne').mp he, sub_self] at key
    linarith [(div_le_one hm).mpr hc]
  · intro h
    simp [h, Law.mean_const]

lemma share_zero (a : Law I) : share a 0 = a := by
  have he : (share a 0).mass = a.mass := by
    funext i
    simp [share, normalize, a.total]
  exact (show ∀ a b : Law I, a.mass = b.mass → a = b from by
    rintro ⟨m,h,t⟩ ⟨n,g,s⟩ e; congr) _ _ he

lemma fac_le (a : Law I) (hn : 0 < N) (hd : Fintype.card I ≤ d) (s : Sorted (priority a N)) :
    (a.pair (aux hn)).mean (fac a s) ≤ h (d*N) / h N := by
  rw [fac_mean]
  exact div_le_div_of_nonneg_right (h_mono (Nat.mul_le_mul_right N hd)) (h_pos hn).le

lemma power_row_eq (a : Law I) (hn : 0 < N) (hr : -1 < r) (hne : r ≠ 0)
    (hd : Fintype.card I ≤ d) (s : Sorted (priority (share a r) N)) :
    let y := moment (a.pair (z hn r)) (G (a.pair (z hn r))) r / moment (z hn r) (G (z hn r)) r
    r * (h (d*N) / h N)^(-r) * V a r = r * y ↔ ∀ i, fac (share a r) s i = h (d*N) / h N := by
  dsimp only
  rw [← moment_eq _ (sortedPair a hn hr s) hne, ← moment_eq _ (asIndex (z_anti hn hr)) hne]
  change _ = r * (moment _ s.rank _ / moment _ idx _) ↔ _
  rw [moment_ratio a hn hr, mul_left_comm r, mul_comm _ (V a r), mul_right_inj' (V_pos a r).ne']
  exact signed_eq_iff _ hr hne _ (fac_one _ s) (fac_le _ hn hd s)

lemma log_row_eq (a : Law I) (hn : 0 < N) (hd : Fintype.card I ≤ d) (s : Sorted (priority a N)) :
    let gap := a.mean (fun i => -logb 2 (a i)) -
      ((a.pair (aux hn)).mean (fun x => logb 2 (G (a.pair (aux hn)) x)) -
        (aux hn).mean (fun j => logb 2 (G (aux hn) j)))
    gap = logb 2 (h (d*N) / h N) ↔ ∀ i, fac a s i = h (d*N) / h N := by
  dsimp only
  rw [row_zero_gap a hn s]
  exact log_eq_iff _ _ (fac_one a s) (fac_le a hn hd s)

lemma log_row_eq_share (a : Law I) (hn : 0 < N) (hd : Fintype.card I ≤ d)
    (s : Sorted (priority (share a 0) N)) :
    let gap := a.mean (fun i => -logb 2 (a i)) -
      ((a.pair (aux hn)).mean (fun x => logb 2 (G (a.pair (aux hn)) x)) -
        (aux hn).mean (fun j => logb 2 (G (aux hn) j)))
    gap = logb 2 (h (d*N) / h N) ↔ ∀ i, fac (share a 0) s i = h (d*N) / h N := by
  revert s
  rw [share_zero]
  exact log_row_eq a hn hd

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem gap_eq (hn : 0 < N) (hr : -1 < r) (hd : ∀ y, Fintype.card (F y) ≤ d)
    (s : ∀ y, Sorted (priority (share (A y) r) N)) :
    arimoto P A r - increment P A (z hn r) r = logb 2 (h (d*N) / h N) ↔
      ∀ y i, fac (share (A y) r) (s y) i = h (d*N) / h N := by
  by_cases hz : r = 0
  · subst r
    have he := P.mean_eq_iff (fun y => (row_zero_bound (A y) hn (hd y)).2)
    rw [Law.mean_sub, Law.mean_sub, Law.mean_const, Law.mean_const] at he
    simp only [z_zero, arimoto, increment, C, condCost, if_true]
    rw [he]
    exact forall_congr' fun y => log_row_eq_share (A y) hn (hd y) (s y)
  have he := P.mean_eq_iff (fun y => (row_bound (A y) hn hr hz (hd y)).1)
  rw [Law.mean_smul, Law.mean_smul, mul_assoc] at he
  have hv := P.mean_pos (fun y => V_pos (A y) r)
  have hy := ratio_pos P A (z hn r) r
  have hc : 0 < h (d*N) / h N := by
    obtain ⟨y⟩ := P.nonempty
    letI := (A y).nonempty
    exact div_pos (h_pos (Nat.mul_pos (Fintype.card_pos.trans_le (hd y)) hn)) (h_pos hn)
  rw [arimoto, if_neg hz, increment_nonzero P A _ hz]
  refine Iff.trans ?_ (he.trans (forall_congr' fun y => power_row_eq (A y) hn hr hz (hd y) (s y)))
  rw [mul_right_inj' hz]
  have hl := logb_mul (b:=2) (rpow_pos_of_pos hc (-r)).ne' hv.ne'
  rw [logb_rpow_eq_mul_logb_of_pos hc] at hl
  let m := P.mean (fun y => V (A y) r)
  change logb 2 m / r - logb 2 (ratio P A (z hn r) r) / r = _ ↔
    (h (d*N) / h N)^(-r) * m = ratio P A (z hn r) r
  rw [← sub_div, div_eq_iff hz]
  constructor
  · intro e
    have hx : logb 2 ((h (d*N) / h N)^(-r) * m) = logb 2 (ratio P A (z hn r) r) := by
      rw [hl]
      unfold m at e
      linarith
    rw [← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (mul_pos (rpow_pos_of_pos hc (-r)) hv),
      hx, rpow_logb (by norm_num) (by norm_num) hy]
  · intro e
    rw [← e, hl]
    unfold m
    ring

end Info.Rank
