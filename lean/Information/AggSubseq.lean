import Information.AggUniform
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

theorem not_slow {d : ℕ → ℕ} (hd : ∀ n, 0 < n → 0 < d n) (hs : ¬ slow d) :
    ∃ η : ℝ, 0 < η ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, 1 < n i ∧ (n i:ℝ)^η ≤ d (n i) := by
  unfold slow at hs
  rw [Metric.tendsto_nhds] at hs
  push_neg at hs
  obtain ⟨η,hη,e⟩ := hs
  have e' : ∃ᶠ n in atTop, η ≤ dist (g (d n) n) 0 := by simpa [frequently_atTop] using e
  have hf : ∃ᶠ n : ℕ in atTop, 1 < n ∧ (n:ℝ)^η ≤ d n := by
    apply (e'.and_eventually (eventually_gt_atTop 1)).mono
    intro n hn
    obtain ⟨k,h⟩ := hn
    have hp := logN_pos h
    have hq := hd n (by omega)
    have hg : 0 ≤ g (d n) n := div_nonneg (log_nonneg (by exact_mod_cast hq)) hp.le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hg,g,le_div_iff₀ hp] at k
    refine ⟨h,?_⟩
    rw [rpow_def_of_pos (by positivity),mul_comm]
    exact (exp_le_exp.mpr k).trans_eq (exp_log (by positivity))
  exact ⟨η,hη,extraction_of_frequently_atTop hf⟩

theorem tail_liminf {d n : ℕ → ℕ} {η : ℝ} (hη : 0 < η) (hn : StrictMono n)
    (hk : ∀ i, 1 < n i ∧ (n i:ℝ)^η ≤ d (n i)) :
    min η 1 / 4 ≤ liminf (fun i => T (d (n i) - 1) (n i)) atTop := by
  have he (i : ℕ) : min η 1 ≤ 4*T (d (n i)-1) (n i) + 3/log (n i) := by
    obtain ⟨h,k⟩ := hk i
    have hp : (1:ℝ) < n i := by exact_mod_cast h
    have hq : 1 < d (n i) := by exact_mod_cast (one_lt_rpow hp hη).trans_le k
    have hg : η ≤ log ((d (n i):ℝ)) / log (n i) := by
      rw [le_div_iff₀ (logN_pos h)]
      have l := log_le_log (rpow_pos_of_pos (one_pos.trans hp) _) k
      rw [log_rpow (one_pos.trans hp)] at l
      exact l
    have hb := truncated_lower (m := d (n i)-1) (by omega) h
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at hb
    exact (min_le_min_right _ hg).trans hb
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun i => T (d (n i)-1) (n i)) := by
    refine ⟨1,?_⟩
    rw [eventually_map]
    apply Eventually.of_forall
    intro i
    change T (d (n i)-1) (n i) ≤ 1
    linarith [(T_bounds (d (n i)-1) (one_pos.trans (hk i).1)).2]
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  have h0 : 0 < min η 1 - 4*r := by linarith
  apply le_liminf_of_le hu.isCoboundedUnder_ge
  filter_upwards [(log_inverse.comp hn.tendsto_atTop).eventually (gt_mem_nhds h0)] with i hi
  change 3 / log (n i) < _ at hi
  linarith [he i]

end Info.Rank.Sharp
