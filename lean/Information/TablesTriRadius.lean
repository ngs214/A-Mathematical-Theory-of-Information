import Information.TablesTriBound
noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Bayes Tables

theorem enum (x : X) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> decide

theorem forward_error (x z : X) (h : z ≠ x) :
    TV (Q z x) (post D (forward z) x) = if z = 1 then 1/5 else 0 := by
  rw [tv_common,common_eq]
  rcases enum x with rfl|rfl|rfl <;> rcases enum z with rfl|rfl|rfl <;>
    first | exact (h rfl).elim |
      norm_num [Q,ans,post,D,tri,forward,fair,Law.pure,Fintype.sum_bool,Fin.sum_univ_three,
        max_def,show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
        show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

theorem backward_error (x z : X) (h : z ≠ x) :
    TV (D x) (post (Q z) (backwards z) x) =
      if z = 1 then 0 else if x = 1 then 1/10 else 1/5 := by
  rw [tv_common,common_eq]
  rcases enum x with rfl|rfl|rfl <;> rcases enum z with rfl|rfl|rfl <;>
    first | exact (h rfl).elim |
      norm_num [Q,ans,post,D,tri,backwards,Law.pure,Fintype.sum_bool,Fin.sum_univ_three,
        max_def,show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
        show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

theorem forward_row (x : X) :
    (∑ z : X, (A.W x).p z * TV (Q z x) (post D (forward z) x)) ≤ 1/10 := by
  have k (z : X) : (A.W x).p z * TV (Q z x) (post D (forward z) x) =
      if z = x then 0 else (1/2) * (if z = 1 then 1/5 else 0) := by
    by_cases e : z = x
    · simp [A,e]
    · rw [forward_error _ _ e]
      simp [A,e]
  simp_rw [k]
  rw [Fin.sum_univ_three]
  rcases enum x with rfl|rfl|rfl <;> norm_num [show (2:X) ≠ 1 by decide,
    show (2:X) ≠ 0 by decide,show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

theorem backward_row (x : X) :
    (∑ z : X, (A.W x).p z * TV (D x) (post (Q z) (backwards z) x)) = 1/10 := by
  have k (z : X) : (A.W x).p z * TV (D x) (post (Q z) (backwards z) x) =
      if z = x then 0 else (1/2) * (if z = 1 then 0 else if x = 1 then 1/10 else 1/5) := by
    by_cases e : z = x
    · simp [A,e]
    · rw [backward_error _ _ e]
      simp [A,e]
  simp_rw [k]
  rw [Fin.sum_univ_three]
  rcases enum x with rfl|rfl|rfl <;> norm_num [show (2:X) ≠ 1 by decide,
    show (2:X) ≠ 0 by decide,show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

def optimum : Exp X := ⟨X,D⟩

theorem upper : gap optimum ≤ 1/10 := by
  apply max_le
  · exact error_bound (U := X) (V := Bool) (prod A optimum).W J.W (fun _ => D) Q forward
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) forward_row
  · exact error_bound (U := Bool) (V := X) J.W (prod A optimum).W Q (fun _ => D) backwards
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun x => (backward_row x).le)

theorem radius_triangle : radius A J = 1/10 := by
  rw [radius,Profile.radius_eq _ exact_gain]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨optimum,le_antisymm upper (lower optimum)⟩
  · rintro _ ⟨D,rfl⟩
    exact lower D

end Info.Triangle
