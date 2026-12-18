import Information.RankHarmonic

/-! Relabeling invariance and the singleton-auxiliary case. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N d : ℕ}

def relabel (e : I ≃ J) (t : J ≃ Fin (Fintype.card J)) :=
  (e.trans t).trans (finCongr (Fintype.card_congr e).symm)

lemma relabel_idx (e : I ≃ J) (t : J ≃ Fin (Fintype.card J)) (i : I) :
    idx (relabel e t i) = idx (t (e i)) := rfl

lemma rank_transport (a : Law I) (b : Law J) (e : I ≃ J) (he : ∀ i, a i = b (e i))
    (f : ℝ → ℝ) (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    a.mean (fun i => f (G a i)) = b.mean (fun j => f (G b j)) := by
  let s : Sorted a.mass := ⟨relabel e (sort b.mass).ord, fun {i j} hij => by
    rw [he,he]
    exact (sort b.mass).sorted hij⟩
  rw [← rank_eq a s f hf, Law.mean, Law.mean, ← e.sum_comp]
  exact sum_congr rfl fun i _ => by rw [he]; rfl

lemma single_mass [Subsingleton J] (b : Law J) (j : J) : b j = 1 := by
  letI : Unique J := ⟨⟨j⟩, fun _ => Subsingleton.elim _ _⟩
  simpa [show (default : J) = j from Subsingleton.elim _ _] using b.total

lemma single_rank [Subsingleton J] (b : Law J) (j : J) : G b j = 1 := by
  letI : Unique J := ⟨⟨j⟩, fun _ => Subsingleton.elim _ _⟩
  rw [G, Sorted.count]
  have he (x : J) : (sort b.mass).ord x ≤ (sort b.mass).ord j := by rw [Subsingleton.elim x j]
  simp [he]

lemma single_C [Subsingleton J] (b : Law J) (r : ℝ) : C b r = 0 := by
  simp [C, moment, single_rank, Law.mean_const]

lemma single_transport [Subsingleton J] (a : Law I) (b : Law J)
    (f : ℝ → ℝ) (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    (a.pair b).mean (fun i => f (G (a.pair b) i)) = a.mean (fun i => f (G a i)) := by
  obtain ⟨j⟩ := b.nonempty
  let e : I × J ≃ I := ⟨Prod.fst, fun i => (i,j),
    fun x => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩
  exact rank_transport _ _ e (by intro i; simp [Law.pair, single_mass, e]) f hf

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem increment_single [Subsingleton J] (b : Law J) (r : ℝ) :
    increment P A b r = condCost P A r := by
  rw [increment, single_C, sub_zero]
  unfold condCost
  split
  · simp_rw [fun y => single_transport (A y) b _ log_mono]
  · rename_i h
    have he (y : Y) : moment ((A y).pair b) (G ((A y).pair b)) r =
        moment (A y) (G (A y)) r := by
      have el := single_transport (A y) b _ (signed_pow_mono r)
      rw [Law.mean_smul, Law.mean_smul] at el
      exact mul_left_cancel₀ h el
    simp_rw [he]

lemma h_one : h 1 = 1 := by simp [h_eq,idx]

theorem harmonic_rank (hr : -1 < r) (hd : ∀ y, Fintype.card (F y) ≤ d) :
    0 ≤ arimoto P A r - condCost P A r ∧
      arimoto P A r - condCost P A r ≤ logb 2 (h d) := by
  simpa [increment_single, h_one] using harmonic_aux P A (Nat.zero_lt_one) hr hd

end Info.Rank
