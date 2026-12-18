import Information.RankAtState

/-! Every nontrivial finite state space has an experiment with two
    nonproportional positive columns, hence an overlap-order obstruction. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X] [Nontrivial X]

def noisy (i : X) : Exp X := ⟨Bool,fun j =>
  ⟨fun b => if b = decide (i = j) then 2/3 else 1/3,
   fun b => by dsimp; split <;> norm_num,
   by rw [Fintype.sum_bool]; by_cases h : i = j <;> norm_num [h]⟩⟩

omit [Fintype X] [Nontrivial X] in
lemma noisy_positive (i : X) (b : Bool) (x : X) : 0 < ((noisy i).W x).p b := by
  simp only [noisy]
  split <;> norm_num

lemma noisy_not_J (i : X) : ¬isJ (noisy i) := by
  rintro ⟨a,ha,he⟩
  have h (b : Bool) : ∃ c : ℝ, 0 < c ∧ ∀ k, ((noisy i).W k).p b = c * a k := by
    obtain ⟨z,c,hc,hz⟩ := iso_ray he b i (noisy_positive i b i)
    change Option X at z
    cases z with
    | none => exact ⟨c,hc,hz⟩
    | some j =>
      obtain ⟨k,hk⟩ := exists_ne j
      have hp := noisy_positive i b k
      rw [hz k] at hp
      simp [disclose,Ne.symm hk] at hp
  obtain ⟨c,hc,ht⟩ := h true
  obtain ⟨d,hd,hf⟩ := h false
  obtain ⟨j,hj⟩ := exists_ne i
  have he' (k : X) : ((noisy i).W k).p true * d = ((noisy i).W k).p false * c := by
    rw [ht,hf]
    ring
  have hi := he' i
  have hj' := he' j
  unfold noisy at hi hj'
  norm_num [hj.symm] at hi hj'
  linarith

theorem overlap_counterexample (X : Type) [Fintype X] [Nontrivial X] :
    ∃ B C : Exp X, (∀ t : Info.Law X, hell B.W t.p ≤ hell C.W t.p) ∧ ¬dom B C ∧ ¬dom C B := by
  let i := Classical.arbitrary X
  exact overlap_insufficient (A:=noisy i) ((cancels_iff _).mpr ⟨true,noisy_positive i true⟩)
    (fun h => noisy_not_J i ((order_iff_J _).mp h))

end Info.Rank
