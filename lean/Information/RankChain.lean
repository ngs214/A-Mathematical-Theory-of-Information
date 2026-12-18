import Information.RankLog

/-! C2. Coordinates numbered from zero, most recent coordinate at the head.
    Each finite tuple is specified by its first k coordinates. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {Ω A Y : Type} [Fintype Ω] {N d k : ℕ}

def pref (x : ℕ → Ω → A) : ℕ → Ω → List A
  | 0 => fun _ => []
  | i+1 => fun u => x i u :: pref x i u

variable (p : Law Ω) (x : ℕ → Ω → A) (W : Ω → Y)

def past (i : ℕ) (u : Ω) := (pref x i u, W u)

lemma chain_prob (i : ℕ) (u : Ω) :
    prob p (pref x (i+1)) W u / prob p (pref x i) W u = prob p (x i) (past x W i) u := by
  rw [prob_eq, prob_eq, prob_eq, div_div_div_cancel_right₀ (atom_pos p W u).ne']
  congr 1
  refine sum_congr rfl fun v _ => ?_
  simp [pref, past, and_assoc]

lemma chain_info (i : ℕ) (u : Ω) :
    density p (pref x (i+1)) W (pref x i) W u = -logb 2 (prob p (x i) (past x W i) u) := by
  rw [density, ← chain_prob, ← logb_inv, inv_div]

lemma chain_step (i : ℕ) :
    H p (pref x (i+1)) W - H p (pref x i) W = H p (x i) (past x W i) := by
  unfold H
  rw [← Law.mean_sub]
  apply congrArg p.mean
  funext u
  rw [← chain_prob, logb_div (prob_pos p (pref x (i+1)) W u).ne' (prob_pos p (pref x i) W u).ne']
  ring

theorem chain_entropy (k : ℕ) :
    H p (pref x k) W = ∑ i ∈ range k, H p (x i) (past x W i) := by
  simp_rw [← chain_step]
  rw [sum_range_sub (fun i => H p (pref x i) W), pref, H_const, sub_zero]

variable {p x W}

theorem chain_Lr (s : ∀ i n, Orders p (pref x i) W (n+1)) (i : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean
      (fun a => |logb 2 (R (s (i+1) n) a / R (s i n) a) -
        (-logb 2 (prob p (x i) (past x W i) a.1))|^r)) atTop (𝓝 0) := by
  simpa only [err, saving, chain_info] using paired_Lr (s (i+1)) (s i) hr

theorem chain_L1 (s : ∀ i n, Orders p (pref x i) W (n+1)) (i : ℕ) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean
      (fun a => |logb 2 (R (s (i+1) n) a / R (s i n) a) -
        (-logb 2 (prob p (x i) (past x W i) a.1))|)) atTop (𝓝 0) := by
  simpa only [rpow_one] using chain_Lr s i (le_refl (1:ℝ))

lemma telescope (hn : 0 < N) (s : ∀ i, Orders p (pref x i) W N) (k : ℕ) :
    ∑ i ∈ range k, (p.pair (aux hn)).mean (fun u => logb 2 (R (s (i+1)) u / R (s i) u)) =
    (p.pair (aux hn)).mean (fun u => logb 2 (R (s k) u / idx u.2)) := by
  simp_rw [fun i u => logb_div (b := 2) (R_pos (s (i+1)) u).ne' (R_pos (s i) u).ne',
    fun u => logb_div (b := 2) (R_pos (s k) u).ne' (idx_pos u.2).ne', Law.mean_sub]
  rw [sum_range_sub (fun i => (p.pair (aux hn)).mean (fun u => logb 2 (R (s i) u)))]
  have e (u : Ω × Fin N) : R (s 0) u = idx u.2 := R_zero (a := ([] : List A)) (s 0) u
  simp only [e]

theorem chain_finite (hn : 0 < N) (s : ∀ i, Orders p (pref x i) W N)
    (hd : SupportLe (pref x k) W d) :
    let gap := H p (pref x k) W -
      ∑ i ∈ range k, (p.pair (aux hn)).mean (fun u => logb 2 (R (s (i+1)) u / R (s i) u))
    0 ≤ gap ∧ gap ≤ logb 2 (h (d*N) / h N) := by
  dsimp only
  rw [telescope, ← meanD_eq]
  exact meanD_bound hn (s k) hd

end Info.Rank
