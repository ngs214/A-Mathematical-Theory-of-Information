import Information.RankRootLaw

/-! Lower-degree moments by simplex padding, then all projected moments.
    Separation and the finite moment criterion recover the atomic weights. -/
noncomputable section
namespace Info.Rank.Rays
open Finset Real Info.Tables
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L m : ℕ}
variable (p : Law X) (K : Channel X Y) (W : Channel X Z)

lemma mono_raise (k : X → ℕ) (a : X → ℝ) (i : X) :
    mono (raiseDeg k i) a = mono k a * a i := by
  simp only [mono,raiseDeg,pow_add,prod_mul_distrib]
  simp

lemma pad (L : ℕ) (k : X → ℕ) :
    integral p K L (mono k) = ∑ i, integral p K L (mono (raiseDeg k i)) := by
  unfold integral
  rw [sum_comm (s:=@univ X _) (t:=@univ (Col p K) _)]
  refine sum_congr rfl fun y _ => ?_
  simp only [mono_raise,← mul_sum,(theta_simplex p K L y).2,mul_one]

def GridEq (K : Channel X Y) (W : Channel X Z) (L : ℕ) :=
  ∀ k : X → ℕ, ∑ i, k i = L → hell K (grid L k) = hell W (grid L k)

theorem lower_moment (hL : 0 < L) (he : GridEq K W L) (k : X → ℕ) (hk : ∑ i, k i ≤ L) :
    integral p K L (mono k) = integral p W L (mono k) := by
  generalize hd : L - ∑ i, k i = d
  induction d generalizing k with
  | zero =>
    have hn : ∑ i, k i = L := by omega
    rw [← hell_integral p K hL k hn,← hell_integral p W hL k hn,he k hn]
  | succ d ih =>
    rw [pad,pad p W]
    exact sum_congr rfl fun i _ => ih _ (by rw [raise_sum];omega) (by rw [raise_sum];omega)

lemma proj_step (L : ℕ) (k : X → ℕ) (v : X → ℝ) (j : ℕ) :
    integral p K L (fun a => mono k a * (proj v a)^(j+1)) =
    ∑ i, v i * integral p K L (fun a => mono (raiseDeg k i) a * (proj v a)^j) := by
  unfold integral
  simp only [mul_sum]
  rw [sum_comm (s:=@univ X _) (t:=@univ (Col p K) _)]
  refine sum_congr rfl fun y _ => ?_
  let a := theta p K L y
  rw [pow_succ]
  generalize hz : (proj v (theta p K L y)) ^ j = b
  rw [proj,mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mono_raise];ring

theorem mixed_moment (hL : 0 < L) (he : GridEq K W L) (k : X → ℕ) (v : X → ℝ)
    (j : ℕ) (hk : (∑ i, k i) + j ≤ L) :
    integral p K L (fun a => mono k a * (proj v a)^j) =
      integral p W L (fun a => mono k a * (proj v a)^j) := by
  induction j generalizing k with
  | zero =>
    simpa using lower_moment p K W hL he k (by omega)
  | succ j ih =>
    rw [proj_step,proj_step]
    exact sum_congr rfl fun i _ => congrArg (v i * ·) (ih _ (by rw [raise_sum];omega))

theorem projected_moment (hL : 0 < L) (he : GridEq K W L) (v : X → ℝ) (j : ℕ) (hj : j ≤ L) :
    integral p K L (fun a => (proj v a)^j) = integral p W L (fun a => (proj v a)^j) := by
  simpa [mono] using mixed_moment p K W hL he (fun _ => 0) v j (by simp [hj])

theorem combined_support (L : ℕ) (hK : directionsLe K m) (hW : directionsLe W m) :
    (supp p K L ∪ supp p W L).card ≤ 2*m := by
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (supp_bound p K L hK) (supp_bound p W L hW)

theorem gamma_equal (hL : 0 < L) (he : GridEq K W L)
    (hs : (supp p K L ∪ supp p W L).card ≤ L+1) : gamma p K L = gamma p W L := by
  let S := supp p K L ∪ supp p W L
  have hK : supp p K L ⊆ S := subset_union_left
  have hW : supp p W L ⊆ S := subset_union_right
  obtain ⟨v,hv⟩ := separate_all S
  funext a
  by_cases ha : a ∈ S
  · refine moments_injective S (proj v) (gamma p K L) (gamma p W L) hv ?_ ha
    intro j hj
    have h := projected_moment p K W hL he v j (Nat.le_of_lt_succ (lt_of_lt_of_le hj hs))
    rwa [integral_on p K L S hK, integral_on p W L S hW] at h
  rw [outside p K L (fun h => ha (hK h)),outside p W L (fun h => ha (hW h))]

lemma match_direction (hL : 0 < L) (hg : gamma p K L = gamma p W L) (y : Col p K) :
    ∃ z : Col p W, theta p W L z = theta p K L y := by
  have hp : 0 < gamma p W L (theta p K L y) := by
    rw [← hg,atom p K hL]
    exact weight_pos _ _ _ _
  obtain ⟨z,_,hz⟩ := mem_image.mp ((atom_pos_iff p W hL _).mp hp)
  exact ⟨z,hz⟩

theorem identical_columns (hL : 0 < L) (hg : gamma p K L = gamma p W L) :
    ∃ e : Col p K ≃ Col p W, ∀ y i, (compactChannel p K i).p y = (compactChannel p W i).p (e y) := by
  choose f hf using match_direction p K W hL hg
  choose g hg' using match_direction p W K hL hg.symm
  have h₁ : Function.LeftInverse g f := fun y =>
    theta_injective p K hL ((hg' _).trans (hf y))
  have h₂ : Function.RightInverse g f := fun z =>
    theta_injective p W hL ((hf _).trans (hg' z))
  refine ⟨⟨f,g,h₁,h₂⟩,fun y i => ?_⟩
  change _ = (compactChannel p W i).p (f y)
  rw [← recover_column p K hL,← recover_column p W hL,hf,hg]

theorem grid_columns (hm : 0 < m) (hK : directionsLe K m) (hW : directionsLe W m)
    (he : GridEq K W (2*m-1)) :
    ∃ e : Col p K ≃ Col p W, ∀ y i, (compactChannel p K i).p y = (compactChannel p W i).p (e y) := by
  have hL : 0 < 2*m-1 := by omega
  exact identical_columns p K W hL (gamma_equal p K W hL he
    ((combined_support p K W _ hK hW).trans (by omega)))

end Info.Rank.Rays
