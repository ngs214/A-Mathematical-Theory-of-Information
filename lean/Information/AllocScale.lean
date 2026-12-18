import Information.AggAlloc

noncomputable section
namespace Info.Rank.Allocation
open Finset Real
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] (w : Weights I) {t : ℝ}

def timesWeight (ht : 0 < t) : Weights I :=
  ⟨fun i => t * w.a i,fun i => mul_nonneg ht.le (w.nn i),
    w.live.imp fun _ h => mul_pos ht h⟩

theorem scaled_factor (ht : 0 < t) (r : ℝ) :
    A (timesWeight w ht) r = t * A w r := by
  unfold A
  split
  · rename_i h
    let p := 1/(1+r)
    have hp : p ≠ 0 := one_div_ne_zero (show 1+r ≠ 0 by linarith)
    have he : S (timesWeight w ht) p = t^p * S w p := by
      rw [S,S,mul_sum]
      exact sum_congr rfl fun i _ => mul_rpow ht.le (w.nn i)
    change normP _ p = t * normP w p
    rw [normP,he,mul_rpow (rpow_nonneg ht.le _) (S_pos w _).le,one_div,rpow_rpow_inv ht.le hp]
    simp [normP]
  apply le_antisymm ((peak_le _).mpr (fun i => mul_le_mul_of_nonneg_left (peak_best w i) ht.le))
  rw [← le_div_iff₀' ht]
  exact (peak_le _).mpr fun i => (le_div_iff₀' ht).mpr (peak_best (timesWeight w ht) i)

theorem unit_increment (ht : 0 < t) (r : ℝ) :
    logb 2 (A (timesWeight w ht) r) - logb 2 (A w r) = logb 2 t := by
  rw [scaled_factor,logb_mul ht.ne' (A_pos _ _).ne',add_sub_cancel_right]

theorem log_substitution (b : Weights B) (u : Weights J) (r : ℝ)
    (h : logb 2 (A w r) ≤ logb 2 (A b r)) :
    logb 2 (A (join w u) r) ≤ logb 2 (A (join b u) r) :=
  logb_le_logb_of_le (by norm_num) (A_pos _ _)
    (A_order w b u r ((logb_le_logb (by norm_num : (1:ℝ)<2) (A_pos _ _) (A_pos _ _)).mp h))

end Info.Rank.Allocation
