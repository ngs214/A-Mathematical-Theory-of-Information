import Information.RankSup
import Mathlib.Logic.Equiv.Fin.Basic

/-! Nonpositive powers below the phase boundary. The first observation-specific
    row is exhausted before the others. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N M d : ℕ}

def winner (a : Law I) : I := (sort a.mass).ord.symm ⟨0,Fintype.card_pos_iff.mpr a.nonempty⟩
def best (a : Law I) := a (winner a)

lemma le_best (a : Law I) (i : I) : a i ≤ best a := by
  apply (sort a.mass).sorted
  simp [winner, Fin.le_def]

def rowOrder (a : Law I) (b : Law J) : I × J ≃ Fin (Fintype.card (I × J)) :=
  ((Equiv.prodCongr (sort a.mass).ord (sort b.mass).ord).trans finProdFinEquiv).trans
    (finCongr (Fintype.card_prod I J).symm)

lemma rowOrder_winner (a : Law I) (b : Law J) (j : J) :
    idx (rowOrder a b (winner a,j)) = G b j := by
  simp [idx, rowOrder, winner, G, Sorted.rank, finProdFinEquiv_apply_val]

lemma low_order_compare (a : Law I) (b : Law J) (hr : r < 0) :
    best a ≤ moment (a.pair b) (G (a.pair b)) r / moment b (G b) r := by
  rw [le_div_iff₀ (moment_pos _ _)]
  have hi := moment_min (a.pair b) (rowOrder a b) r
  have h : moment (a.pair b) (fun x => idx (rowOrder a b x)) r ≤
      moment (a.pair b) (G (a.pair b)) r := by nlinarith
  refine le_trans ?_ h
  rw [moment, moment, Law.pair_mean]
  have h1 := single_le_sum (s:=univ) (f:=fun i => a i * b.mean
    (fun j => (idx (rowOrder a b (i,j)))^r)) (fun i _ =>
      (mul_pos (a.pos i) (b.mean_pos (fun j => rpow_pos_of_pos (idx_pos _) _))).le)
      (mem_univ (winner a))
  simp only [rowOrder_winner] at h1
  exact h1

def sPower (N : ℕ) (r : ℝ) := ∑ j ∈ range N, ((j:ℝ)+1)^r

lemma sPower_eq (N : ℕ) (r : ℝ) : sPower N r = ∑ j : Fin N, (idx j)^r :=
  (Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j:ℝ)+1)^r) N).symm

lemma h_eq_range (N : ℕ) : h N = ∑ j ∈ range N, 1 / ((j:ℝ)+1) := by
  rw [h_eq]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / ((j:ℝ)+1)) N

lemma sPower_pos (hn : 0 < N) (r : ℝ) : 0 < sPower N r :=
  sum_pos (fun j _ => by positivity) (nonempty_range_iff.mpr hn.ne')

lemma sPower_h_ratio (hr : r ≤ -1) (hl : N ≤ M) :
    sPower M r * h N ≤ sPower N r * h M := by
  induction M, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have he : sPower (m+1) r = sPower m r + ((m:ℝ)+1)^r := sum_range_succ _ _
    have hh : h (m+1) = h m + 1 / ((m:ℝ)+1) := by
      rw [h_eq_range, h_eq_range, sum_range_succ]
    rw [he, hh, add_mul, mul_add]
    refine add_le_add ih ?_
    rw [h_eq_range, sPower, mul_sum, sum_mul]
    refine sum_le_sum fun j hj => ?_
    have h1 : (j:ℝ)+1 ≤ (m:ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (le_trans (mem_range.mp hj).le hm) 1
    have hw : ((m:ℝ)+1)^(r+1) ≤ ((j:ℝ)+1)^(r+1) := by
      rcases hr.eq_or_lt with e|e
      · simp [e]
      · exact (rpow_le_rpow_iff_of_neg (by positivity) (by positivity) (by linarith)).mpr h1
    rw [rpow_add (by positivity), rpow_add (by positivity), rpow_one, rpow_one] at hw
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hw

lemma z_low (hn : 0 < N) (j : Fin N) : z hn (-1) j = 1 / (N:ℝ) := by
  simp [z_scaled, zsum]

lemma moment_uniform (hn : 0 < N) (r : ℝ) : moment (z hn (-1)) (G (z hn (-1))) r =
    (1 / (N:ℝ)) * sPower N r := by
  rw [moment, Law.mean]
  simp_rw [z_low]
  rw [← mul_sum]
  congr 1
  have hs := (sort (z hn (-1)).mass).ord.sum_comp (fun j => (idx j)^r)
  rw [← sPower_eq] at hs
  conv_rhs at hs => rw [Fintype.card_fin]
  exact hs

lemma moment_max (a : Law I) (hn : 0 < N) (r : ℝ) :
    moment (a.pair (z hn (-1))) (G (a.pair (z hn (-1)))) r ≤
    (best a * (1 / (N:ℝ))) * sPower (Fintype.card I * N) r := by
  let b := a.pair (z hn (-1))
  have hs := (sort b.mass).ord.sum_comp (fun j => (idx j)^r)
  rw [← sPower_eq] at hs
  conv_rhs at hs => rw [Fintype.card_prod, Fintype.card_fin]
  rw [← hs, mul_sum, moment, Law.mean]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (rpow_pos_of_pos (idx_pos _) _).le
  simp only [Law.pair, z_low]
  exact mul_le_mul_of_nonneg_right (le_best a _) (by positivity)

lemma low_order_squeeze (a : Law I) (hn : 0 < N) (hr : r ≤ -1) (hd : Fintype.card I ≤ d) :
    moment (a.pair (z hn (-1))) (G (a.pair (z hn (-1)))) r / moment (z hn (-1)) (G (z hn (-1))) r
    ≤ (h (d*N) / h N) * best a := by
  let m := Fintype.card I * N
  have hm : N ≤ m := Nat.le_mul_of_pos_left N (Fintype.card_pos_iff.mpr a.nonempty)
  have h1 := sPower_h_ratio hr hm
  have h2 := mul_le_mul_of_nonneg_left (h_mono (Nat.mul_le_mul_right N hd)) (sPower_pos hn r).le
  have h3 : sPower m r ≤ h (d*N) / h N * sPower N r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (h_pos hn), mul_comm (h (d*N))]
    exact h1.trans h2
  rw [div_le_iff₀ (moment_pos _ _), moment_uniform]
  refine (moment_max a hn r).trans ?_
  have ha : 0 < best a := a.pos _
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ best a * (1 / (N:ℝ)))).trans_eq ?_
  ring

end Info.Rank
