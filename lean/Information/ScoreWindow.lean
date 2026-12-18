import Information.ScoreVariance
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale.Score

def distWindow (n k l : ℕ) (r : ℝ) :=
  if k = 0 then z n (l+1)-r else min (z n (l+1)-r) (r-z n (k-1))

theorem score_window (A : Chan) {n k l b : ℕ} {r : ℝ} (hr : 0 ≤ r) (hb : 0 < b)
    (hk : k ≤ l) (hl : l < n^2) (hl' : r < z n (l+1)) (hk' : 0 < k → z n (k-1) < r) :
    distWindow n k l r ^ 2 * windowErr A k l ≤ mse A n r ∧
    mse A n r ≤ endZ n ^ 2*S A square n - 2*r*endZ n*S A linear n + r^2 + epsilon n b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (window A k l 1 hk le_rfl).2 (sq_nonneg _))
    apply tail_mse
    · unfold distWindow
      split
      · linarith
      next h => exact le_min (by linarith) (sub_nonneg.mpr (hk' (Nat.pos_of_ne_zero h)).le)
    intro i hi
    simp only [Set.mem_setOf_eq,Set.mem_Icc,not_and,not_le] at hi
    rcases lt_or_ge i k with h|h
    · have he : 0 < k := by omega
      have hu := (z_mono hn).monotone (show min i (n^2) ≤ k-1 by omega)
      rw [distWindow,if_neg he.ne']
      exact (min_le_right _ _).trans (le_abs.mpr (Or.inr (by unfold X;linarith)))
    have hu := (z_mono hn).monotone (show l+1 ≤ min i (n^2) by specialize hi h; omega)
    have he : distWindow n k l r ≤ z n (l+1)-r := by unfold distWindow;split <;> simp
    exact he.trans (le_abs.mpr (Or.inl (by unfold X;linarith)))
  rw [mse_eq]
  obtain ⟨h1,h2⟩ := moments A hn hb
  linarith [mul_nonneg hr h1.1,h2.2]

theorem first_zero (A : SeriesChan) :
    FirstEquiv A (ref 0) ↔ Tendsto (fun n => S (A n) linear n) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa only [a,zero_div] using ((two_scores A le_rfl).mp h).1
  intro h
  have h1 := (mean_iff A 0 linear lip1).mp h
  apply ((first_concentrate A le_rfl).2.trans (transform A le_rfl)).mpr
  intro ε hε
  have hu := h1.div_const ε
  rw [zero_div] at hu
  apply squeeze_zero (fun _ => prob_pos _ _) _ hu
  intro n
  rw [le_div_iff₀' hε]
  apply compare ((has_prob _ _).mul_left ε) (has_mean (A n) (g:=X n) fun _ => z_unit _ _)
  intro i
  have hn : 0 ≤ X n i := (z_unit _ _).1
  split
  next hi =>
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
    simpa [a,abs_of_nonneg hn] using hi
  rw [mul_zero]
  exact mul_nonneg hn (mass_nonneg _ _)

theorem unknown (A : SeriesChan) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    reversibleAt A (back r) ↔
      Tendsto (fun n => S (A n) linear n) atTop (𝓝 r) ∧
      Tendsto (fun n => S (A n) square n) atTop (𝓝 (r^2)) := by
  have h := a_back hr hr'
  rw [reversibleAt,and_iff_right h.1,two_scores A h.1,h.2]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,by simpa only [sub_add_cancel,zero_add] using h2.add (h1.pow 2)⟩
  rintro ⟨h1,h2⟩
  exact ⟨h1,by simpa only [sub_self] using h2.sub (h1.pow 2)⟩
end Info.Scale.Score
