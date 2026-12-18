import Information.RankTangent
import Mathlib.Algebra.Order.Rearrangement

/-! D3. Operational ranks and independent finite auxiliaries on their actual support.
    A is an indexed family of positive posterior lists with law P on the observations. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N : ℕ}

abbrev G (a : Law I) := (sort a.mass).rank

lemma idx_mono : Monotone (idx (N:=N)) := by
  intro i j hij
  unfold idx
  exact_mod_cast Nat.add_le_add_right hij 1

lemma rank_min (a : Law I) (s : Sorted a.mass) (e : I ≃ Fin (Fintype.card I))
    (f : ℝ → ℝ) (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    a.mean (fun i => f (s.rank i)) ≤ a.mean (fun i => f (idx (e i))) := by
  have h : Antivary a.mass (fun i => f (s.rank i)) := by
    intro i j hlt
    apply s.sorted
    by_contra! h
    exact hlt.not_le (hf _ _ (s.pos j) (idx_mono h.le))
  have g := h.sum_mul_le_sum_mul_comp_perm (σ := e.trans s.ord.symm)
  simpa [Law.mean, Sorted.rank] using g

lemma rank_eq (a : Law I) (s : Sorted a.mass) (f : ℝ → ℝ)
    (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    a.mean (fun i => f (s.rank i)) = a.mean (fun i => f (G a i)) :=
  le_antisymm (rank_min a s (sort _).ord f hf) (rank_min a (sort _) s.ord f hf)

lemma signed_pow_mono (r : ℝ) (u v : ℝ) (hu : 0 < u) (h : u ≤ v) :
    r * u^r ≤ r * v^r := by
  rcases lt_or_ge r 0 with e|e
  · exact mul_le_mul_of_nonpos_left ((rpow_le_rpow_iff_of_neg (hu.trans_le h) hu e).mpr h) e.le
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow hu.le h e) e

lemma moment_min (a : Law I) (e : I ≃ Fin (Fintype.card I)) (r : ℝ) :
    r * moment a (G a) r ≤ r * moment a (fun i => idx (e i)) r := by
  have h := rank_min a (sort _) e (fun v => r * v^r) (signed_pow_mono r)
  rwa [Law.mean_smul, Law.mean_smul] at h

lemma moment_eq (a : Law I) (s : Sorted a.mass) (hne : r ≠ 0) :
    moment a s.rank r = moment a (G a) r := by
  have he := rank_eq a s (fun v => r * v^r) (signed_pow_mono r)
  rw [Law.mean_smul, Law.mean_smul] at he
  exact mul_left_cancel₀ hne he

lemma log_mono (u v : ℝ) (hu : 0 < u) (h : u ≤ v) : logb 2 u ≤ logb 2 v :=
  logb_le_logb_of_le (by norm_num) hu h

lemma log_min (a : Law I) (e : I ≃ Fin (Fintype.card I)) :
    a.mean (fun i => logb 2 (G a i)) ≤ a.mean (fun i => logb 2 (idx (e i))) :=
  rank_min a (sort _) e _ log_mono

def asIndex {b : Law (Fin N)} (hb : Antitone b.mass) : Sorted b.mass where
  ord := finCongr (Fintype.card_fin N).symm
  sorted := fun h => hb h

lemma asIndex_rank {b : Law (Fin N)} (hb : Antitone b.mass) :
    (asIndex hb).rank = idx := rfl

lemma z_anti (hn : 0 < N) (hr : -1 < r) : Antitone (z hn r).mass := by
  intro i j hij
  rw [z_scaled, z_scaled]
  exact div_le_div_of_nonneg_right ((rpow_le_rpow_iff_of_neg (idx_pos j) (idx_pos i)
    (by linarith : -(1+r) < 0)).mpr (idx_mono hij)) (zsum_pos hn r).le

lemma aux_anti (hn : 0 < N) : Antitone (aux hn).mass := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (one_div_le_one_div_of_le (idx_pos i) (idx_mono hij)) (h_pos hn).le

lemma moment_pos (a : Law I) (r : ℝ) : 0 < moment a (G a) r :=
  a.mean_pos fun _ => rpow_pos_of_pos (Sorted.pos _ _) _

/-- C for one list. -/
def C (b : Law J) (r : ℝ) :=
  if r = 0 then b.mean (fun j => logb 2 (G b j)) else logb 2 (moment b (G b) r) / r

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

/-- C for the posterior lists. The average is inside the logarithm. -/
def condCost (r : ℝ) :=
  if r = 0 then P.mean (fun y => (A y).mean (fun i => logb 2 (G (A y) i)))
  else logb 2 (P.mean (fun y => moment (A y) (G (A y)) r)) / r

def increment (b : Law J) (r : ℝ) :=
  condCost P (fun y => (A y).pair b) r - C b r

def increments (r : ℝ) : Set ℝ :=
  {v | ∃ (J : Type) (_ : Fintype J) (b : Law J), v = increment P A b r}

def U (r : ℝ) := sSup (increments P A r)

def arimoto (r : ℝ) :=
  if r = 0 then P.mean (fun y => (A y).mean (fun i => -logb 2 (A y i)))
  else logb 2 (P.mean (fun y => V (A y) r)) / r

def ratio (b : Law J) (r : ℝ) :=
  P.mean (fun y => moment ((A y).pair b) (G ((A y).pair b)) r / moment b (G b) r)

lemma ratio_pos (b : Law J) (r : ℝ) : 0 < ratio P A b r :=
  P.mean_pos fun _ => div_pos (moment_pos _ _) (moment_pos _ _)

lemma increment_nonzero (b : Law J) (hne : r ≠ 0) :
    increment P A b r = logb 2 (ratio P A b r) / r := by
  simp only [increment, C, condCost, if_neg hne, ratio, Law.mean_div]
  rw [logb_div (P.mean_pos (fun y => moment_pos ((A y).pair b) r)).ne'
    (moment_pos b r).ne', sub_div]

end Info.Rank
