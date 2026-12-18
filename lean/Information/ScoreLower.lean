import Information.ScoreLowerOuter
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale.Score

variable {r s : ℝ} {A B : SeriesChan}

theorem odd_order (h : sharp A r) (k : sharp B s) (hs : 0 ≤ s)
    (e : ∀ n : ℕ, A (2*n+1) = B (2*n+1)) : r ≤ s := by
  apply le_of_not_gt
  intro hsr
  obtain ⟨u,h₁,h₂⟩ := exists_between hsr
  have low := h.1 u (hs.trans h₁.le) h₂
  have high := k.2 u h₁
  have he : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by dsimp; omega) tendsto_id
  have lim := (Tendsto.add low high).comp he
  simp only [Function.comp_def,e,err,pm_loss,sub_add_cancel,zero_add] at lim
  exact (one_ne_zero : (1:ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds lim)

theorem odd_force (hr : 0 ≤ r) (hs : 0 ≤ s) (h : FirstEquiv A (ref s))
    (e : ∀ n : ℕ, A (2*n+1) = ref r (2*n+1)) : s = r := by
  have a := (sharp_iff hs).mp h
  have b : sharp (ref r) r := (sharp_iff hr).mp ⟨first_refl _,first_refl _⟩
  exact le_antisymm (odd_order a b hr e) (odd_order b a hs (fun n => (e n).symm))

def alternate (r : ℝ) (q : ℕ → ℝ) (hq : ∀ n, q n ∈ Set.Icc (0:ℝ) 1) : SeriesChan :=
  fun n => if n % 2 = 0 then random (q n) (hq n) (ref 0 n) (ref (2*r) n) else ref r n

theorem alternate_irreversible (hr : 0 < r) (q : ℕ → ℝ) (hq : ∀ n, q n ∈ Set.Icc (0:ℝ) 1) :
    ∀ s : ℝ, 0 ≤ s → ¬ FirstEquiv (alternate r q hq) (ref s) := by
  intro s hs k
  have he := odd_force hr.le hs k (fun n => by
    rw [alternate,if_neg (by omega)])
  subst s
  have bad := (first_concentrate _ hr.le).2.mp k (r/2) (half_pos hr)
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by dsimp; omega) tendsto_id
  have lim := bad.comp ht
  have lim' := (outer_limit hr q hq).comp ht
  simp only [Function.comp_def,alternate,show ∀ n : ℕ, 2*n % 2 = 0 by intro; omega,if_true] at lim
  exact zero_ne_one (tendsto_nhds_unique lim lim')

/-- Necessity in T10. The state and action types and all real payoffs may
    vary with the block length. The two score sequences agree pointwise. -/
theorem one_insufficient (hr : 0 < r)
    {X U : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
    (F : ∀ n, X n → U n → ℝ) :
    ∃ A : SeriesChan, (∀ n, value (A n) (F n) = value (ref r n) (F n)) ∧
      (∀ s : ℝ, 0 ≤ s → ¬ FirstEquiv A (ref s)) := by
  have h : ∀ n, ∃ q ∈ Set.Icc (0:ℝ) 1,
      (1-q) * value (ref 0 n) (F n) + q * value (ref (2*r) n) (F n) =
        value (ref r n) (F n) := fun n => blend_exists
    (value_mono (ref_mono hr.le n) (F n))
    (value_mono (ref_mono (by linarith) n) (F n))
  choose q hq he using h
  refine ⟨alternate r q hq,fun n => ?_,alternate_irreversible hr q hq⟩
  rw [alternate]
  split
  · exact (random_value _ _ _ _ _).trans (he n)
  · rfl

end Info.Scale.Score
