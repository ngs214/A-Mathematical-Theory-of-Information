import Information.RankCoin
import Information.AggDisplay
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Rank

variable {I : Type} [Fintype I]

/-- Discrete layered entropy, Definition 1, equation (6), arXiv:2501.13736v4.
The finite support convention eliminates the remaining zero summands. -/
def layered (a : Law I) :=
  a.mean fun i => G a i * logb 2 (G a i) - (G a i - 1) * logb 2 (G a i - 1)

theorem sum_fair (a : Law I) (h : Fintype.card I = 2) (e : ∀ i, a i = 1/2)
    (f : ℝ → ℝ) : a.mean (fun i => f (G a i)) = (f 1 + f 2) / 2 := by
  rw [Law.mean]
  simp only [e,← mul_sum]
  have hh := (sort a.mass).ord.sum_comp (fun j => f (idx j))
  conv_rhs at hh => rw [h]
  rw [show (∑ i, f (G a i)) = ∑ j : Fin 2, f (idx j) from hh]
  norm_num [Fin.sum_univ_two,idx]
  ring

theorem layered_fair (a : Law I) (h : Fintype.card I = 2) (e : ∀ i, a i = 1/2) :
    C a 0 = 1/2 ∧ layered a = 1 := by
  have he := logb_self_eq_one (by norm_num : (1:ℝ)<2)
  unfold C layered
  simp only [if_true]
  rw [sum_fair a h e (fun x => logb 2 x),sum_fair a h e (fun x =>
    x * logb 2 x - (x-1) * logb 2 (x-1))]
  norm_num [he]

theorem distinct_increments [Subsingleton I] (b : Law I) :
    C (b.pair fair) 0 - C b 0 = 1/2 ∧
    layered (b.pair fair) - layered b = 1 := by
  have hn : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr
    ⟨b.nonempty.some,fun _ => Subsingleton.elim _ _⟩
  have hc : Fintype.card (I × Fin 2) = 2 := by simp [hn]
  have e : ∀ i, b.pair fair i = 1/2 := fun i => by simp [Law.pair,single_mass,fair]
  obtain ⟨h,k⟩ := layered_fair _ hc e
  have hl : layered b = 0 := by simp [layered,single_rank,Law.mean_const]
  rw [h,k,hl,single_C,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end Info.Rank
