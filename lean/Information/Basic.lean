import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open Finset
open scoped Classical
namespace Info

structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

abbrev Channel (X Y : Type) [Fintype Y] := X → Law Y
abbrev Experiment (S Y : Type) [Fintype Y] := Channel S Y

variable {X Y Z S I R T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]
  [Fintype I] [Fintype R] [Fintype T]

def Law.mass (p : Law X) (E : Finset X) : ℝ := ∑ x ∈ E, p.p x

theorem Law.mass_le (p : Law X) (E : Finset X) : p.mass E ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun x _ _ => p.nonneg x)).trans_eq p.total

def Law.pure (x : X) : Law X where
  p y := if x = y then 1 else 0
  nonneg y := by split <;> simp
  total := by simp

def Law.map (p : Law X) (f : X → Y) : Law Y where
  p y := ∑ x, if f x = y then p.p x else 0
  nonneg _ := sum_nonneg fun x _ => by split <;> simp [p.nonneg]
  total := by rw [sum_comm]; simp [p.total]

theorem Law.map_map (p : Law X) (f : X → Y) (g : Y → Z) (z : Z) :
    ((p.map f).map g).p z = (p.map (g ∘ f)).p z := by
  simp only [map, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

def Law.prod (p : Law X) (q : Law Y) : Law (X × Y) where
  p xy := p.p xy.1 * q.p xy.2
  nonneg _ := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum, q.total, p.total]

theorem Law.avg_le (p : Law X) (f : X → ℝ) {b : ℝ} (h : ∀ x, f x ≤ b) :
    (∑ x, p.p x * f x) ≤ b := by
  calc
    _ ≤ ∑ x, p.p x * b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)
    _ = b := by rw [← sum_mul, p.total, one_mul]

def idChan (X : Type) [Fintype X] : Channel X X := Law.pure

/-- The prior of the seed precedes the universal input quantifier. -/
def Sim (A : Channel I Y) (B : Channel S Z) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (p : Law R) (e : R → S → I) (d : R → Y → Z),
    ∀ s z, (B s).p z = ∑ r, p.p r * ((A (e r s)).map (d r)).p z

theorem sim_pure {A : Channel I Y} {B : Channel S Z} (e : S → I) (d : Y → Z)
    (h : ∀ s z, (B s).p z = ((A (e s)).map d).p z) : Sim A B := by
  refine ⟨Unit, inferInstance, Law.pure (), fun _ => e, fun _ => d, fun s z => ?_⟩
  simpa [Law.pure] using h s z

theorem sim_refl (A : Channel I Y) : Sim A A :=
  sim_pure id id fun s z => by simp [Law.map]

theorem sim_trans {A : Channel I Y} {B : Channel S Z} {C : Channel X T}
    (ab : Sim A B) (bc : Sim B C) : Sim A C := by
  obtain ⟨R, fR, p, e, d, h⟩ := ab
  obtain ⟨U, fU, q, a, b, k⟩ := bc
  refine ⟨U × R, inferInstance, q.prod p, fun ur => e ur.2 ∘ a ur.1,
    fun ur => b ur.1 ∘ d ur.2, fun x t => ?_⟩
  rw [k, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  simp only [Function.comp_apply, Law.prod, ← Law.map_map, mul_assoc, ← mul_sum]
  congr 1
  simp only [Law.map, h, ite_sum_zero]
  rw [sum_comm]
  simp only [mul_sum, mul_ite, mul_zero, ite_sum_zero]

def Mutual (A : Channel I Y) (B : Channel S Z) : Prop := Sim A B ∧ Sim B A

def TV (p q : Law X) : ℝ := sSup (Set.range fun E : Finset X => |p.mass E - q.mass E|)

def common (t : ℝ) (p q : Law X) : ℝ := ∑ x, min (p.p x) (t * q.p x)

/-- D2, on nonempty channel alphabets and positive prices. -/
def overlap (t : ℝ) (A : Channel I Y) (B : Channel S Z) : ℝ :=
  sSup {v | ∃ C : Channel S Z, Sim A C ∧
    v = sInf (Set.range fun s => common t (B s) (C s))}
def loss (t : ℝ) (A : Channel I Y) (B : Channel S Z) : ℝ :=
  1 - overlap t A B

def bits (x : ℝ) : ℝ := Real.logb 2 x
def guessRank (order : X ≃ Fin (Fintype.card X)) (x : X) : ℕ := (order x).val + 1
end Info
