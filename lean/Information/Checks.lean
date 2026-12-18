import Information.PairGuess
import Information.ScaleErase
import Information.ClosingGap
import Information.BlockLists
noncomputable section
open Finset
open scoped Classical
namespace Info
theorem Block.missed_counts : ∀ s : Finset Point,
    (s.card = 0 → 6 - (Block.starts s).card = 6) ∧
    (s.card = 1 → 6 - (Block.starts s).card = 3) ∧
    (s.card = 2 → 6 - (Block.starts s).card = 1) := by decide

theorem Mark.pair_unit : N pairReward = 1 := by
  have h (x : Pair4) : peak (pairReward x) = 1/6 := by
    refine le_antisymm (peak_le _ (fun y => ?_)) ?_
    · unfold pairReward;split <;> norm_num
    simpa [pairReward] using le_peak (pairReward x) x
  simp only [N,h,sum_const,card_univ,pairs,nsmul_eq_mul]
  norm_num

theorem Mark.normalized :
    (H four pairReward / N pairReward = 1/3 ∧ H bit pairReward / N pairReward = 1/3) ∧
    (H four mark / N mark = 1 ∧ H bit mark / N mark = 5/6) := by
  norm_num [pair_unit,flat_success both_flat.1,flat_success both_flat.2,values.1,values.2.1,values.2.2]

theorem Mark.three_list (L : ℕ) :
    firstMass (uniform (Fin 6)) (2*L) = min 1 ((L:ℝ)/3) := by
  rw [Block.equal_mass]
  norm_num
  congr 1
  ring

theorem Scale.ternary_delivery (f : Fin 3 → Fin 4) (hf : valid f)
    (hs : (univ.image f).card ≤ 2) : (∃ i, f i = 3) ∧ (correct f:ℝ)/3 ≤ 1/3 := by
  have he : ∀ f : Fin 3 → Fin 4, valid f → (univ.image f).card ≤ 2 → ∃ i, f i = 3 := by
    unfold valid
    decide
  exact ⟨he f hf hs,div_le_div_of_nonneg_right (by exact_mod_cast (enum_E f hf).2 hs) (by norm_num)⟩
end Info
