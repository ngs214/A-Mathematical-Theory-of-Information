import Information.AggTail
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N m d : ℕ}

theorem log_h (hn : 0 < N) : log N ≤ h N := by
  have k := strictMono_eulerMascheroniSeq.monotone (Nat.zero_le N)
  rw [eulerMascheroniSeq_zero,eulerMascheroniSeq] at k
  have l := log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ N+1 by linarith)
  unfold h
  linarith

theorem h_log (hn : 0 < N) : h N ≤ 1 + log N := by
  have k := strictAnti_eulerMascheroniSeq'.antitone (show 1 ≤ N from hn)
  rw [eulerMascheroniSeq'_one,eulerMascheroniSeq',if_neg hn.ne'] at k
  unfold h
  linarith

theorem harmonic_loss (hm : 0 < m) (hn : 0 < N) :
    min (log ((m:ℝ)+1)) (log N) ≤ h N - h (N/m) + 2 := by
  rcases Nat.eq_zero_or_pos (N/m) with h0|hp
  · rw [h0,show h 0 = 0 by simp [h_eq]]
    linarith [log_h hn,min_le_right (log ((m:ℝ)+1)) (log N)]
  have h1 : log (N/m:ℕ) + log m ≤ log N := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.div_mul_le_self N m)
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : log ((m:ℝ)+1) ≤ log m + log 2 := by
    rw [← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have h3 : h (N/m) ≤ 1 + log (N/m:ℕ) := h_log hp
  linarith [log_h hn,min_le_left (log ((m:ℝ)+1)) (log N),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem T_bounds (m : ℕ) (hn : 0 < N) : 0 ≤ T m N ∧ 4*T m N ≤ 1 := by
  have hp := h_pos hn
  constructor
  · exact div_nonneg (sub_nonneg.mpr (h_mono (Nat.div_le_self _ _))) (by positivity)
  rw [T,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h0 : h 0 = 0 := by simp [h_eq]
  linarith [h_mono (Nat.zero_le (N/m))]

theorem logN_pos (hn : 1 < N) : 0 < log N := log_pos (by exact_mod_cast hn)

theorem truncated_lower (hm : 0 < m) (hn : 1 < N) :
    min (log ((m:ℝ)+1) / log N) 1 ≤ 4*T m N + 3 / log N := by
  have hp := logN_pos hn
  have hn' : 0 < N := by omega
  have he := h_pos hn'
  have k : 4*T m N*h N = h N - h (N/m) := by
    rw [T]
    field_simp
    ring
  have h1 : h N ≤ 1+log N := h_log hn'
  obtain ⟨h2,h3⟩ := T_bounds m hn'
  apply le_of_mul_le_mul_right _ hp
  rw [min_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne',
    one_mul,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith [harmonic_loss hm hn',mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*T m N)]

def g (d N : ℕ) := log d / log N

theorem g_lower (hd : 0 < d) (hn : 1 < N) {r : ℝ}
    (hr : ∀ u : Trial d N, u.measure (by omega) (tail 1) < r) (hp : 0 < r) :
    min (g d N) 1 ≤ 4*r + 3 / log N := by
  cases d with
  | zero => contradiction
  | succ m =>
    rcases Nat.eq_zero_or_pos m with h0|hm
    · subst m
      simp [g]
      have := logN_pos hn
      positivity
    have hb := truncated_lower hm hn
    obtain ⟨u,hu⟩ := tail_lower hm (show 0 < N by omega)
    simp only [g,Nat.cast_succ]
    exact hb.trans (add_le_add_right (by linarith [hr u] : 4*T m N ≤ 4*r) _)

end Info.Rank.Sharp
