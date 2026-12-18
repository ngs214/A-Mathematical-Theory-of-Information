import Information.ScaleLaws
import Mathlib.Order.Antisymmetrization

/-! C6, operations.tex:71–76. Genuine quotient by mutual simulation,
with a distinct bottom element for the empty sum. -/
noncomputable section
open scoped Classical
namespace Info.Scale
abbrev Q := Antisymmetrization Chan (· ≤ ·)
def Algebra := WithBot Q
instance : PartialOrder Algebra := inferInstanceAs (PartialOrder (WithBot Q))
def cls (A : Chan) : Algebra := (↑(toAntisymmetrization (α:=Chan) (· ≤ ·) A) : WithBot Q)
instance : Zero Algebra := ⟨(⊥ : WithBot Q)⟩
instance : One Algebra := ⟨cls (J 1)⟩

private def repr (x : Q) : Chan := ofAntisymmetrization (· ≤ ·) x

instance : Add Algebra := ⟨fun a b =>
  match (a : Option Q), (b : Option Q) with
  | none, _ => b
  | _, none => a
  | some x, some y => cls (plus (repr x) (repr y))⟩

instance : Mul Algebra := ⟨fun a b =>
  match (a : Option Q), (b : Option Q) with
  | some x, some y => cls (times (repr x) (repr y))
  | _, _ => 0⟩

namespace Algebra
variable {A B : Chan}

@[simp] theorem cls_le : cls A ≤ cls B ↔ A ≤ B :=
  (WithBot.coe_le_coe).trans toAntisymmetrization_le_toAntisymmetrization_iff

@[simp] theorem cls_eq : cls A = cls B ↔ equiv A B := by
  rw [le_antisymm_iff,cls_le,cls_le]
  rfl

@[simp] theorem zero_le (x : Algebra) : 0 ≤ x := (bot_le : (⊥ : WithBot Q) ≤ x)
@[simp] theorem cls_ne_zero : cls A ≠ 0 :=
  (WithBot.coe_ne_bot : ((toAntisymmetrization (α:=Chan) (· ≤ ·) A : Q) : WithBot Q) ≠ ⊥)
@[simp] theorem cls_not_le_zero : ¬ cls A ≤ 0 := fun h => cls_ne_zero (le_antisymm h (zero_le _))

theorem cases (x : Algebra) : x = 0 ∨ ∃ A, x = cls A := by
  change Option Q at x
  cases x with
  | none => exact Or.inl rfl
  | some q =>
    refine Or.inr ⟨repr q, ?_⟩
    exact congrArg some (toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q).symm

private theorem rep (A : Chan) :
    equiv (repr (toAntisymmetrization (α:=Chan) (· ≤ ·) A)) A :=
  cls_eq.mp (congrArg some (toAntisymmetrization_ofAntisymmetrization (· ≤ ·)
    (toAntisymmetrization (α:=Chan) (· ≤ ·) A)))

@[simp] theorem cls_add (A B : Chan) : cls A + cls B = cls (plus A B) :=
  cls_eq.mpr ⟨plus_mono (rep A).1 (rep B).1, plus_mono (rep A).2 (rep B).2⟩

@[simp] theorem cls_mul (A B : Chan) : cls A * cls B = cls (times A B) :=
  cls_eq.mpr (times_equiv (rep A) (rep B))

@[simp] theorem zero_add' (a : Algebra) : 0 + a = a := by
  rcases cases a with rfl|⟨_,rfl⟩ <;> rfl
@[simp] theorem add_zero' (a : Algebra) : a + 0 = a := by
  rcases cases a with rfl|⟨_,rfl⟩ <;> rfl

@[simp] theorem zero_mul' (a : Algebra) : 0 * a = 0 := rfl
@[simp] theorem mul_zero' (a : Algebra) : a * 0 = 0 := by
  rcases cases a with rfl|⟨_,rfl⟩ <;> rfl

theorem add_assoc' (a b c : Algebra) : a + b + c = a + (b + c) := by
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;>
    rcases cases c with rfl|⟨C,rfl⟩ <;> simp [plus_assoc]

theorem mul_assoc' (a b c : Algebra) : a * b * c = a * (b * c) := by
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;>
    rcases cases c with rfl|⟨C,rfl⟩ <;> simp [times_assoc]

theorem add_comm' (a b : Algebra) : a+b = b+a := by
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;>
    simp [plus_comm]

theorem mul_comm' (a b : Algebra) : a*b = b*a := by
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;>
    simp [times_comm]

theorem mul_one' (a : Algebra) : a*1 = a := by
  change a * cls (J 1) = a
  rcases cases a with rfl|⟨A,rfl⟩ <;> simp [times_one]

theorem right_distrib' (a b c : Algebra) : (a+b)*c = a*c + b*c := by
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;>
    rcases cases c with rfl|⟨C,rfl⟩ <;> simp [distrib]

instance : CommSemiring Algebra where
  add_assoc := add_assoc'
  add_comm := add_comm'
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  mul_one := mul_one'
  one_mul a := (mul_comm' 1 a).trans (mul_one' a)
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib a b c := by rw [mul_comm',right_distrib',mul_comm' b,mul_comm' c]
  right_distrib := right_distrib'

theorem add_right_mono {a b : Algebra} (c : Algebra) (h : a ≤ b) : a+c ≤ b+c := by
  rcases cases c with rfl|⟨C,rfl⟩
  · simpa
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;> simp at h ⊢
  · exact (plus_ge C B).trans (plus_swap C B)
  · exact plus_mono h le_rfl

theorem mul_right_mono {a b : Algebra} (c : Algebra) (h : a ≤ b) : a*c ≤ b*c := by
  rcases cases c with rfl|⟨C,rfl⟩
  · simp
  rcases cases a with rfl|⟨A,rfl⟩ <;> rcases cases b with rfl|⟨B,rfl⟩ <;> simp at h ⊢
  exact times_mono h le_rfl

theorem ordered (a b c d : Algebra) (h : a ≤ b) (k : c ≤ d) :
    a+c ≤ b+d ∧ a*c ≤ b*d := by
  constructor
  · apply (add_right_mono c h).trans
    rw [add_comm b, add_comm b]
    exact add_right_mono b k
  · apply (mul_right_mono c h).trans
    rw [mul_comm b, mul_comm b]
    exact mul_right_mono b k

theorem one_ref : (1 : Algebra) = cls (J 1) := rfl
theorem tag_mul (A : Chan) (n : ℕ+) : cls A * cls (J n) = cls (tag A n) :=
  (cls_mul _ _).trans (cls_eq.mpr (times_tag A n))

theorem tag_add (A : Chan) (n : ℕ+) : cls (tag A n) = n.val • cls A := by
  induction n using PNat.recOn with
  | one => exact (cls_eq.mpr (one_tag A)).trans (one_smul _ _).symm
  | succ n ih =>
    rw [cls_eq.mpr (succ_tag A n),← cls_add,ih]
    change _ = (n.val+1) • cls A
    rw [succ_nsmul,add_comm]

end Algebra
end Info.Scale
