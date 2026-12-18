import Information.Continuation
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y X U : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype U]
    [Nonempty I] [Nonempty U]

def weightSum (F : X → U → ℝ) := ∑ a : X × U, F a.1 a.2
theorem normalization (F : X → U → ℝ) (hn : ∀ x u, 0 ≤ F x u) (h : F ≠ fun _ _ => 0) :
    0 < weightSum F ∧ 0 < N F ∧
    ∃ p : Law (X × U), (∀ x u, joint p x u = F x u / weightSum F) ∧
      (∀ C : Channel X U, dot (joint p) C = dot F C / weightSum F) ∧
      (∀ (I Y : Type) [Fintype I] [Fintype Y] [Nonempty I] (A : Channel I Y),
        H A (joint p) / N (joint p) = H A F / N F) := by
  haveI : Nonempty X := by
    rcases isEmpty_or_nonempty X with hem|hne
    · exact False.elim (h (funext fun x => isEmptyElim x))
    exact hne
  have hp : 0 < weightSum F := by
    apply sum_pos' (fun i _ => hn _ _)
    by_contra! he
    exact h (funext fun x => funext fun u =>
      le_antisymm (he (x,u) (mem_univ _)) (hn _ _))
  let p : Law (X × U) := ⟨fun i => (weightSum F)⁻¹ * F i.1 i.2,fun i =>
    mul_nonneg (inv_nonneg.mpr hp.le) (hn _ _),by rw [← mul_sum];exact inv_mul_cancel₀ hp.ne'⟩
  have hj : joint p = fun x u => (weightSum F)⁻¹ * F x u := rfl
  have he := prior_pos p
  rw [hj,scale_N _ _ (inv_nonneg.mpr hp.le)] at he
  refine ⟨hp,pos_of_mul_pos_right he (inv_nonneg.mpr hp.le),p,?_,?_,?_⟩
  · intro x u;rw [hj,div_eq_inv_mul]
  · intro C
    rw [hj,div_eq_inv_mul]
    simp only [dot,mul_sum,mul_assoc]
  intro I Y _ _ _ A
  rw [hj,scale_N _ _ (inv_nonneg.mpr hp.le),H_scale _ _ _ (inv_nonneg.mpr hp.le),
    mul_div_mul_left _ _ (inv_ne_zero hp.ne')]

theorem same_values {S Z : Type} [Fintype S] [Fintype Z] [Nonempty S] [Nonempty Z] [Nonempty Y]
    (A : Channel I Y) (B : Channel S Z) :
    Mutual A B ↔ ∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty X] [Nonempty U],
      ∀ F : X → U → ℝ, (∀ x u, 0 ≤ F x u) → H A F = H B F := by
  rw [Mutual,task_order A B,task_order B A]
  exact ⟨fun h X U _ _ _ _ F hf => le_antisymm (h.2 X U F hf) (h.1 X U F hf),
    fun h => ⟨fun X U _ _ _ _ F hf => (h X U F hf).ge,fun X U _ _ _ _ F hf => (h X U F hf).le⟩⟩

theorem multiple {X Y J : Type} [Fintype J] {E : X → X → Prop} {D : Y → Y → Prop}
    (hd : Transitive D) (hr : Reflexive D) (f : (J → X) → Y)
    (h : ∀ (u v : J → X) i, E (u i) (v i) → (∀ j, j ≠ i → u j = v j) → D (f u) (f v))
    (u v : J → X) (hu : ∀ j, E (u j) (v j)) : D (f u) (f v) := by
  let g (s : Finset J) (j : J) := if j ∈ s then v j else u j
  have hh (s) : D (f u) (f (g s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [g] using hr (f u)
    | @insert i s hi ih =>
      apply hd ih
      apply h _ _ i
      · simpa only [g,if_neg hi,mem_insert_self,if_true] using hu i
      intro j hj
      simp [g,hj]
  simpa [g] using hh univ
end Info
