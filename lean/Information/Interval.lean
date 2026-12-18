import Information.Cover
noncomputable section
open Filter Topology
namespace Info.Block

theorem step_le (n : ℕ) : stepSize n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

theorem exp_bound (n m : ℕ) : 1 - S n m ≤ Real.exp (-(m * stepSize n)) := by
  have h : 1 - stepSize n ≤ Real.exp (-stepSize n) := by
    linarith [Real.add_one_le_exp (-stepSize n)]
  rw [← mul_neg, Real.exp_nat_mul]
  exact le_trans (by linarith [lower n m]) (pow_le_pow_left₀ (sub_nonneg.mpr (step_le n)) h m)

theorem high (n h : ℕ) : 1 - S n (2^(n+h)) ≤ Real.exp (-(2^h)) := by
  have he : ((2^(n+h) : ℕ) : ℝ) * stepSize n = (2:ℝ)^h := by
    push_cast
    unfold stepSize
    rw [pow_add, mul_comm ((2:ℝ)^n), mul_assoc, ← mul_pow]
    norm_num
  simpa only [he] using exp_bound n (2^(n+h))

theorem low (n h : ℕ) : S n (2^(n-h)) ≤ stepSize n + stepSize h := by
  apply le_trans (upper n _)
  have hn : 0 ≤ stepSize n := by unfold stepSize; positivity
  have hh : 0 ≤ stepSize h := by unfold stepSize; positivity
  rcases le_total h n with hle|hle
  · have he : stepSize n = stepSize (n-h) * stepSize h := by
      unfold stepSize
      rw [← pow_add, Nat.sub_add_cancel hle]
    apply le_trans _ (le_add_of_nonneg_left hn)
    rw [he, ← mul_assoc]
    push_cast
    unfold stepSize
    rw [← mul_pow]
    norm_num
  · rw [Nat.sub_eq_zero_of_le hle]
    simpa using hh

theorem choose_budget (n h : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ m : ℕ, 2^(n-h) ≤ m ∧ m ≤ 2^(n+h) ∧
      |S n m - a| ≤ stepSize n + stepSize h + Real.exp (-(2^h)) := by
  have hn : 0 ≤ stepSize n := by unfold stepSize; positivity
  have hh : 0 ≤ stepSize h := by unfold stepSize; positivity
  have hp := Real.exp_pos (-((2:ℝ)^h))
  have hle : 2^(n-h) ≤ (2:ℕ)^(n+h) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hi : a ≤ S n (2^(n+h))
  · have hex : ∃ k : ℕ, 2^(n-h) ≤ k ∧ a ≤ S n k := ⟨_,hle,hi⟩
    let k := Nat.find hex
    obtain ⟨hmin,hval⟩ := Nat.find_spec hex
    refine ⟨k,hmin,Nat.find_min' hex ⟨hle,hi⟩,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hval)]
    change S n k - a ≤ _
    change 2^(n-h) ≤ k at hmin
    have hk : 0 < k := lt_of_lt_of_le (by positivity) hmin
    rcases hmin.eq_or_lt with he|hlt
    · rw [← he]
      linarith [low n h,ha.1]
    · have hm : ¬ (2^(n-h) ≤ k-1 ∧ a ≤ S n (k-1)) :=
        Nat.find_min hex (show k-1 < k by omega)
      have hl : S n (k-1) < a := lt_of_not_ge fun hge => hm ⟨by omega,hge⟩
      have hu := (step n (k-1)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
      linarith
  · refine ⟨_,hle,le_rfl,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hi))]
    linarith [high n h,ha.2]

theorem interval_strong (h : ℕ → ℕ) (hd : Tendsto h atTop atTop)
    (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : ℕ → ℕ, (∀ n, 2^(n-h n) ≤ M n ∧ M n ≤ 2^(n+h n)) ∧
      Tendsto (fun n => S n (M n)) atTop (𝓝 a) := by
  choose M h1 h2 h3 using fun n => choose_budget n (h n) a ha
  refine ⟨M,fun n => ⟨h1 n,h2 n⟩,?_⟩
  have t1 : Tendsto stepSize atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have t2 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hd
  have t3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp t2
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun i => abs_nonneg _) h3 (by
    simpa only [Function.comp_def,zero_add] using (t1.add (t1.comp hd)).add t3)

/-- The lower bound is written without truncated subtraction, even for h n > n. -/
theorem attainable_interval (h : ℕ → ℕ) (hd : Tendsto h atTop atTop)
    (_hs : Tendsto (fun n => (h n : ℝ) / n) atTop (𝓝 0))
    (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : ℕ → ℕ, (∀ n, 0 < M n ∧ 2^n ≤ M n * 2^(h n) ∧ M n ≤ 2^(n+h n)) ∧
      Tendsto (fun n => S n (M n)) atTop (𝓝 a) := by
  obtain ⟨M,b,t⟩ := interval_strong h hd a ha
  refine ⟨M,fun n => ⟨lt_of_lt_of_le (by positivity) (b n).1,?_,(b n).2⟩,t⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (b n).1)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end Info.Block
