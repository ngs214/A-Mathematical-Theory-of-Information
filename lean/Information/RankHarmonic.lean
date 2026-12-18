import Information.RankCost

/-! L3, both finite harmonic inequalities. Calculations are for operational
    ranks. In particular no entropy is used in defining the quantity increment. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N d : ℕ}

def sortedPair (a : Law I) (hn : 0 < N) (hr : -1 < r)
    (s : Sorted (priority (share a r) N)) : Sorted (a.pair (z hn r)).mass where
  ord := s.ord
  sorted := fun h => (power_priority_iff a hn hr _ _).mp (s.sorted h)

def sortedAux (a : Law I) (hn : 0 < N) (s : Sorted (priority a N)) :
    Sorted (a.pair (aux hn)).mass where
  ord := s.ord
  sorted := fun h => (priority_iff a hn _ _).mp (s.sorted h)

lemma row_bound (a : Law I) (hn : 0 < N) (hr : -1 < r) (hne : r ≠ 0)
    (hd : Fintype.card I ≤ d) :
    let y := moment (a.pair (z hn r)) (G (a.pair (z hn r))) r / moment (z hn r) (G (z hn r)) r
    r * (h (d*N) / h N)^(-r) * V a r ≤ r * y ∧ r * y ≤ r * V a r := by
  dsimp only
  rw [← moment_eq _ (sortedPair a hn hr (sort _)) hne,
    ← moment_eq _ (asIndex (z_anti hn hr)) hne]
  exact row_two_sided a hn hr hne hd (sort _)

lemma z_zero (hn : 0 < N) : z hn 0 = aux hn := by
  have hz : zsum N 0 = h N := by
    simp [zsum, h_eq, one_div, rpow_neg_one]
  have he : (z hn 0).mass = (aux hn).mass := by
    funext j
    rw [z_scaled, hz]
    simp [aux, one_div, rpow_neg_one]
  exact (show ∀ a b : Law (Fin N), a.mass = b.mass → a = b from by
    rintro ⟨m,h,t⟩ ⟨n,g,s⟩ e; congr) _ _ he

lemma row_zero_gap (a : Law I) (hn : 0 < N) (s : Sorted (priority a N)) :
    a.mean (fun i => -logb 2 (a i)) -
      ((a.pair (aux hn)).mean (fun x => logb 2 (G (a.pair (aux hn)) x)) -
        (aux hn).mean (fun j => logb 2 (G (aux hn) j))) =
    (a.pair (aux hn)).mean (defect a s) := by
  rw [← rank_eq _ (sortedAux a hn s) _ log_mono, ← rank_eq _ (asIndex (aux_anti hn)) _ log_mono]
  have he : defect a s = fun x => -logb 2 (a x.1) - (logb 2 (s.rank x) - logb 2 (idx x.2)) := by
    funext x
    rw [defect, logb_div (div_pos (idx_pos _) (a.pos _)).ne' (s.pos x).ne',
      logb_div (idx_pos _).ne' (a.pos _).ne']
    ring
  rw [he, Law.mean_sub, Law.mean_sub, Law.pair_mean _ _ (fun x => -logb 2 (a x.1))]
  simp only [Law.mean_const, asIndex_rank]
  rw [Law.pair_mean _ _ (fun x => logb 2 (idx x.2))]
  exact congrArg (fun z => a.mean (fun i => -logb 2 (a i)) -
    ((a.pair (aux hn)).mean (fun x => logb 2 (s.rank x)) - z))
    (a.mean_const ((aux hn).mean fun j => logb 2 (idx j))).symm

lemma row_zero_bound (a : Law I) (hn : 0 < N) (hd : Fintype.card I ≤ d) :
    let gap := a.mean (fun i => -logb 2 (a i)) -
      ((a.pair (aux hn)).mean (fun x => logb 2 (G (a.pair (aux hn)) x)) -
        (aux hn).mean (fun j => logb 2 (G (aux hn) j)))
    0 ≤ gap ∧ gap ≤ logb 2 (h (d*N) / h N) := by
  let s := sort (priority a N)
  dsimp only
  rw [row_zero_gap a hn s]
  have hm := ((a.pair (aux hn)).jensen_exp (defect a s)).trans_eq (defect_moment a hn s)
  have hb := hm.trans (div_le_div_of_nonneg_right (h_mono (Nat.mul_le_mul_right N hd)) (h_pos hn).le)
  exact ⟨Law.mean_nonneg _ (defect_nonneg _ _),
    (le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) hb)).mpr hb⟩

lemma signed_log_le {x y : ℝ} (hne : r ≠ 0) (hx : 0 < x) (hy : 0 < y) (h : r*x ≤ r*y) :
    logb 2 x / r ≤ logb 2 y / r := by
  rcases lt_or_gt_of_ne hne with hr|hr
  · exact div_le_div_of_nonpos_of_le hr.le (log_mono _ _ hy (by nlinarith))
  · exact div_le_div_of_nonneg_right (log_mono _ _ hx
      ((mul_le_mul_iff_of_pos_left hr).mp h)) hr.le

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem harmonic_aux (hn : 0 < N) (hr : -1 < r) (hd : ∀ y, Fintype.card (F y) ≤ d) :
    0 ≤ arimoto P A r - increment P A (z hn r) r ∧
    arimoto P A r - increment P A (z hn r) r ≤ logb 2 (h (d*N) / h N) := by
  by_cases hz : r = 0
  · subst r
    simp only [z_zero, arimoto, increment, C, condCost, if_true]
    have hl := P.mean_nonneg (fun y => (row_zero_bound (A y) hn (hd y)).1)
    have hh := (P.mean_mono (fun y => (row_zero_bound (A y) hn (hd y)).2)).trans_eq
      (P.mean_const _)
    rw [Law.mean_sub, Law.mean_sub, Law.mean_const] at hl hh
    exact ⟨hl,hh⟩
  have hv := P.mean_pos (fun y => V_pos (A y) r)
  have hy := ratio_pos P A (z hn r) r
  have hc : 0 < h (d*N) / h N := by
    obtain ⟨y⟩ := P.nonempty
    letI := (A y).nonempty
    exact div_pos (h_pos (Nat.mul_pos (Fintype.card_pos.trans_le (hd y)) hn)) (h_pos hn)
  have hl := P.mean_mono (fun y => (row_bound (A y) hn hr hz (hd y)).1)
  have hh := P.mean_mono (fun y => (row_bound (A y) hn hr hz (hd y)).2)
  rw [Law.mean_smul, Law.mean_smul, mul_assoc] at hl
  rw [Law.mean_smul, Law.mean_smul] at hh
  rw [arimoto, if_neg hz, increment_nonzero P A _ hz]
  refine ⟨sub_nonneg.mpr (signed_log_le hz hy hv hh), ?_⟩
  have he := signed_log_le hz (mul_pos (rpow_pos_of_pos hc (-r)) hv) hy hl
  rw [logb_mul (by positivity) hv.ne', logb_rpow_eq_mul_logb_of_pos hc, add_div,
    neg_mul, neg_div, mul_div_cancel_left₀ _ hz] at he
  linarith

end Info.Rank
