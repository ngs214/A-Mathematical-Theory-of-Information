import Information.Basic

/-! A finite channel as a distribution of deterministic maps. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]

def table (A : Channel X Y) : Law (X → Y) where
  p f := ∏ i, (A i).p (f i)
  nonneg f := prod_nonneg fun i _ => (A i).nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : X => Y) (fun i y => (A i).p y)]
    simp [Law.total]

def Realizes (A : Channel X Y) (p : Law R) (f : R → X → Y) : Prop :=
  ∀ i y, (A i).p y = (p.map fun r => f r i).p y

theorem table_realizes (A : Channel X Y) : Realizes A (table A) id := by
  intro i y
  let w (j : X) (z : Y) := (A j).p z * if j = i then (if z = y then (1:ℝ) else 0) else 1
  have hw : (∏ j, ∑ z, w j z) = (A i).p y := by
    rw [prod_eq_single i]
    · simp [w]
    · intro b _ h
      simp [w, h, Law.total]
    · simp
  rw [← hw, Fintype.prod_sum (κ := fun _ : X => Y)]
  refine sum_congr rfl fun f _ => ?_
  dsimp only [w, id, table]
  rw [prod_mul_distrib, prod_eq_single i (f := fun j => if j = i then
    (if f j = y then (1:ℝ) else 0) else 1)]
  · simp
  · intro b _ h
    simp [h]
  · simp

theorem push_avg (p : Law R) (f : R → Y) (g : Y → ℝ) :
    (∑ y, (p.map f).p y * g y) = ∑ r, p.p r * g (f r) := by
  simp only [Law.map, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem table_eval (A : Channel X Y) (i : X) (g : Y → ℝ) :
    (∑ y, (A i).p y * g y) = ∑ f, (table A).p f * g (f i) := by
  simp only [table_realizes A i]
  exact push_avg _ _ _

end Info.Scale
