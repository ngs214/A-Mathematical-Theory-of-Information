import Information.ScaleErasure

noncomputable section
open Finset Real Filter Topology Sum
open scoped Classical
namespace Info.Scale

def rare (t : ℝ) := (2:ℝ)^(-√t)
theorem rare_pos (t : ℝ) : 0 < rare t := rpow_pos_of_pos zero_lt_two _
theorem rare_prob (t : ℝ) : rare t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(rare_pos _).le, rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (sqrt_nonneg _))⟩

def rareSeries (K : ℝ) (t : ℕ → ℝ) : SeriesChan := fun n =>
  erasing (words K n) (rare (t n)) (rare_prob _)

theorem rare_moment (K t : ℝ) (n : ℕ) :
    (2:ℝ)^(t*Kround K n) * rare t ≤
      moment (erasing (words K n) _ (rare_prob t)) n (M:=words K n) id t := by
  let M := words K n
  let A := erasing M _ (rare_prob t)
  let g (i : Fin M) (y : A.Y) :=
    (uniform M).p i * (A.W i).p y * (2:ℝ)^(t*Z A n (M:=M) id i y)
  have he : moment A n (M:=M) id t = ∑ i, ∑ y, g i y := by
    rw [moment,avg,Fintype.sum_prod_type]
    rfl
  rw [he,← avg_const (uniform M) (_ * _)]
  apply sum_le_sum
  intro i _
  apply le_trans _ (single_le_sum (f:=g i)
    (fun y _ => mul_nonneg (mul_nonneg (Law.nonneg _ _) (Law.nonneg _ _))
      (rpow_nonneg zero_le_two _)) (mem_univ (inl i)))
  have hz : Z A n (M:=M) id i (inl i) = Kround K n := by
    rw [Z,erasing_rank _ _ (rare_pos t)]
    simp [M,words,powTwo_bits,Kround]
  dsimp only [g]
  rw [hz]
  have hy : (A.W i).p (inl i) = rare t := by simp [A]
  rw [hy]
  exact le_of_eq (by ring)

theorem rare_bounds (K : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Kround K n - 1/√t ≤ Gamma (erasing (words K n) _ (rare_prob t)) K t n ∧
    Gamma (erasing (words K n) _ (rare_prob t)) K t n ≤ Kround K n := by
  refine ⟨?_,(Gamma_range _ _ _ _).2⟩
  apply le_trans _ ((Gamma_max _ _ _ _).2 id)
  apply le_of_mul_le_mul_left _ ht
  rw [← Real.rpow_le_rpow_left_iff one_lt_two,moment_eq _ _ _ ht.ne',mul_sub,
    show t*(1/√t) = √t by
      rw [← mul_div_assoc,mul_one,div_eq_iff (sqrt_pos.mpr ht).ne',mul_self_sqrt ht.le],
    sub_eq_add_neg,rpow_add zero_lt_two]
  exact rare_moment _ _ _

theorem rare_limit {t : ℕ → ℝ} (h : Tendsto t atTop atTop) :
    Tendsto (fun n => √(t n)) atTop atTop ∧ Tendsto (fun n => rare (t n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => √(t n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually (eventually_ge_atTop (b^2))] with n hn
    exact (le_abs_self b).trans ((sqrt_sq_eq_abs b).ge.trans (Real.sqrt_le_sqrt hn))
  refine ⟨hs,?_⟩
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hs.const_mul_atTop (Real.log_pos one_lt_two))).congr'
  filter_upwards with n
  simp [rare,Real.rpow_def_of_pos zero_lt_two]

theorem diverging {K : ℝ} (hk : 0 ≤ K) {t : ℕ → ℝ} (h : Tendsto t atTop atTop) :
    FirstEquiv (rareSeries K t) (ref 0) ∧
    (∀ n, 0 < t n →
      Kround K n - 1/√(t n) ≤ Gamma (rareSeries K t n) K (t n) n ∧
      Gamma (rareSeries K t n) K (t n) n ≤ Kround K n) ∧
    Tendsto (fun n => Gamma (rareSeries K t n) K (t n) n) atTop (𝓝 K) := by
  obtain ⟨hs,hu⟩ := rare_limit h
  refine ⟨?_,fun n hn => rare_bounds _ hn _,?_⟩
  · rw [FirstEquiv,(rate_references _ le_rfl).1,EReal.coe_zero]
    refine ⟨ctx_nonnegative _,?_⟩
    apply (first_sim le_rfl).mpr
    intro r hr
    have he : simulate (rareSeries K t) (labels 0) := by
      change Tendsto _ _ _
      simp only [labels,mul_zero,Nat.floor_zero]
      exact squeeze_zero (fun _ => err_nn _ _) (fun n => erasing_sim _ (rare_prob (t n))) hu
    exact ⟨_,he,(rate_labels le_rfl).eventually (ge_mem_nhds hr)⟩
  · have hl := (Kround_limit hk).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hs)
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (Kround_limit hk) _
      (Eventually.of_forall fun n => (Gamma_range _ _ _ _).2)
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
    exact (rare_bounds K hn n).1
end Info.Scale
