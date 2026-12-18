import Information.RankEquality

/-! A constant defect forces full support. If both dimensions exceed one
    the penultimate rank cannot occur in the resulting arithmetic progressions. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Y : Type} [Fintype I] [Fintype Y] {r : ℝ} {N d : ℕ}

lemma h_strict : StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [h, harmonic_succ, Rat.cast_add]
  exact lt_add_of_pos_right _ (by simp; positivity)

lemma fac_full (a : Law I) (hn : 0 < N) (s : Sorted (priority a N))
    (hc : ∀ x, fac a s x = h (d*N) / h N) : Fintype.card I = d := by
  have he := fac_mean a hn s
  rw [funext hc, Law.mean_const] at he
  exact (Nat.eq_of_mul_eq_mul_right hn
    (h_strict.injective ((div_left_inj' (h_pos hn).ne').mp he))).symm

lemma fac_step (a : Law I) (hn : 0 < N) (s : Sorted (priority a N))
    {c : ℝ} (hc : ∀ x, fac a s x = c) (i : I) (j : Fin N) :
    (s.ord (i,j)).val + 1 = ((s.ord (i,⟨0,hn⟩)).val + 1) * (j.val + 1) := by
  let k : Fin N := ⟨0,hn⟩
  have he := (hc (i,j)).trans (hc (i,k)).symm
  change idx j / a i / s.rank (i,j) = idx k / a i / s.rank (i,k) at he
  rw [show idx k = 1 by simp [k,idx]] at he
  have hp := a.pos i
  have hj := s.pos (i,j)
  have hk := s.pos (i,k)
  field_simp at he
  have ht : s.rank (i,j) = s.rank (i,k) * idx j := by
    apply mul_left_cancel₀ hp.ne'
    linarith
  unfold Sorted.rank idx at ht
  exact_mod_cast ht

lemma penultimate (hd : 1 < d) (hn : 1 < N) (a j : ℕ) (ha : a ≤ d) (hj : j ≤ N) :
    a*j+1 ≠ d*N := by
  intro e
  rcases ha.eq_or_lt with rfl|h
  · rcases hj.eq_or_lt with rfl|h
    · omega
    · nlinarith
  · nlinarith

lemma fac_impossible (a : Law I) (hn : 1 < N) (hd : 1 < d) (s : Sorted (priority a N))
    (hc : ∀ x, fac a s x = h (d*N) / h N) : False := by
  have hn' : 0 < N := by omega
  have hm := fac_full a hn' s hc
  have hcard : Fintype.card (I × Fin N) = d*N := by
    rw [Fintype.card_prod, Fintype.card_fin, hm]
  have h2 : 2 ≤ d*N := by nlinarith
  let k : Fin (Fintype.card (I × Fin N)) := ⟨d*N-2, by omega⟩
  obtain ⟨⟨i,j⟩,hij⟩ := s.ord.surjective k
  let u := (s.ord (i,⟨0,hn'⟩)).val + 1
  have hu : u ≤ d := by
    let t : Fin N := ⟨N-1,by omega⟩
    have hl := (s.ord (i,t)).isLt
    have hh := hl.trans_eq hcard
    have he := fac_step a hn' s hc i t
    change _ = u * (t.val + 1) at he
    rw [show t.val + 1 = N by dsimp [t]; omega] at he
    exact le_of_mul_le_mul_right (by omega : u*N ≤ d*N) hn'
  apply penultimate hd hn u (j.val+1) hu j.isLt
  unfold u
  rw [← fac_step a hn' s hc, hij]
  dsimp [k]
  omega

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem harmonic_strict (hn : 1 < N) (hr : -1 < r) (hd : ∀ y, Fintype.card (F y) ≤ d)
    (hd' : 1 < d) :
    arimoto P A r - increment P A (z (Nat.zero_lt_of_lt hn) r) r < logb 2 (h (d*N) / h N) := by
  have hn' := Nat.zero_lt_of_lt hn
  refine lt_of_le_of_ne (harmonic_aux P A hn' hr hd).2 ?_
  intro e
  obtain ⟨y⟩ := P.nonempty
  exact fac_impossible _ hn hd' _ ((gap_eq P A hn' hr hd (fun _ => sort _)).mp e y)

end Info.Rank
