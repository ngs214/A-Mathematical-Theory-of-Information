import Information.RankLow

/-! T3. All real moment orders, including the boundary -1. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N d : ℕ}
variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

def minEntropy := -logb 2 (P.mean (fun y => best (A y)))

def target (r : ℝ) := if -1 < r then arimoto P A r else minEntropy P A / |r|

lemma target_low (hr : r ≤ -1) : target P A r =
    logb 2 (P.mean (fun y => best (A y))) / r := by
  rw [target, if_neg (not_lt.mpr hr), minEntropy, abs_of_neg (by linarith), neg_div_neg_eq]

theorem all_increment_le (b : Law J) (r : ℝ) :
    increment P A b r ≤ target P A r := by
  rcases lt_or_ge (-1) r with h|h
  · simpa [target, h] using increment_le P A b h
  have hr : r < 0 := by linarith
  rw [target_low P A h, increment_nonzero _ _ _ hr.ne]
  have hlo := P.mean_mono (fun y => low_order_compare (A y) b hr)
  exact signed_log_le hr.ne (ratio_pos _ _ _ _)
    (P.mean_pos (fun y => (A y).pos _)) (mul_le_mul_of_nonpos_left hlo hr.le)

/-- j^(-(1+r)₊) normalized on 1,...,N. -/
def extremizer (hn : 0 < N) (r : ℝ) := z hn (max r (-1))

lemma extremizer_formula (hn : 0 < N) (r : ℝ) (j : Fin N) :
    extremizer hn r j =
      (idx j)^(-max (1+r) 0) / ∑ k : Fin N, (idx k)^(-max (1+r) 0) := by
  rw [extremizer, z_scaled, zsum, add_max, show (1:ℝ) + -1 = 0 by ring]

theorem all_order_bound (hn : 0 < N) (r : ℝ) (hd : ∀ y, Fintype.card (F y) ≤ d) :
    0 ≤ target P A r - increment P A (extremizer hn r) r ∧
    target P A r - increment P A (extremizer hn r) r ≤ logb 2 (h (d*N) / h N) := by
  rcases lt_or_ge (-1) r with h1|h1
  · rw [target, if_pos h1, extremizer, max_eq_left h1.le]
    exact harmonic_aux P A hn h1 hd
  refine ⟨sub_nonneg.mpr (all_increment_le _ _ _ _), ?_⟩
  have hr : r < 0 := by linarith
  rw [target_low P A h1, extremizer, max_eq_right h1, increment_nonzero _ _ _ hr.ne]
  have hm := P.mean_mono (fun y => low_order_squeeze (A y) hn h1 (hd y))
  rw [Law.mean_smul] at hm
  obtain ⟨y⟩ := P.nonempty
  have hd1 := (Fintype.card_pos_iff.mpr (A y).nonempty).trans_le (hd y)
  have hc := (one_le_div (h_pos hn)).mpr (h_mono (Nat.le_mul_of_pos_left N hd1))
  have hb : 0 < P.mean (fun y => best (A y)) := P.mean_pos fun y => (A y).pos _
  have he := log_mono _ _ (ratio_pos P A (z hn (-1)) r) hm
  rw [logb_mul (one_pos.trans_le hc).ne' hb.ne'] at he
  rw [← sub_div, div_le_iff_of_neg hr]
  have hv := logb_nonneg (by norm_num : (1:ℝ) < 2) hc
  linarith [mul_le_mul_of_nonneg_left h1 hv]

theorem all_order_lim (r : ℝ) :
    Tendsto (fun n => increment P A (extremizer (Nat.succ_pos n) r) r) atTop (𝓝 (target P A r)) := by
  obtain ⟨d,hd,hs⟩ := card_bound (F:=F)
  have h := squeeze_zero (fun n => (all_order_bound P A (Nat.succ_pos n) r hs).1)
    (fun n => (all_order_bound P A (Nat.succ_pos n) r hs).2) (log_ratio_lim hd)
  simpa using h.const_sub (target P A r)

theorem all_order_sup (r : ℝ) : U P A r =
    if -1 < r then arimoto P A r else minEntropy P A / |r| := by
  have hu : ∀ v ∈ increments P A r, v ≤ target P A r := by
    rintro _ ⟨J,fJ,b,rfl⟩
    exact all_increment_le P A b r
  have hm (n : ℕ) : increment P A (extremizer (Nat.succ_pos n) r) r ∈ increments P A r :=
    ⟨Fin (n+1), inferInstance, extremizer _ _, rfl⟩
  exact le_antisymm (csSup_le ⟨_,hm 0⟩ hu)
    (le_of_tendsto (all_order_lim P A r) (Eventually.of_forall fun n =>
      le_csSup ⟨_,hu⟩ (hm n)))

end Info.Rank
