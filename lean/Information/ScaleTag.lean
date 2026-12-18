import Information.ScaleAdd

/-! W ⊗ Iₙ. The label is an actual independently noiseless coordinate. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale

def tag (A : Chan) (n : ℕ+) : Chan where
  X := A.X × Fin n
  Y := A.Y × Fin n
  W x := (A.W x.1).map fun y => (y,x.2)

theorem tag_law (A : Chan) (n : ℕ+) (i : A.X) (j : Fin n) (y : A.Y) (k : Fin n) :
    ((tag A n).W (i,j)).p (y,k) = (A.W i).p y * (idChan (Fin n) j).p k := by
  simp only [tag, Law.map, idChan, Law.pure, Prod.mk.injEq]
  rw [sum_eq_single y]
  · by_cases h : j = k <;> simp [h]
  · intro z _ h
    simp [h]
  · simp

theorem recode {A B : Chan} (e : A.X → B.X) (d : B.Y → A.Y)
    (h : ∀ x w, avg (A.W x) w = avg (B.W (e x)) (w ∘ d)) : A ≤ B := by
  apply sim_pure e d
  intro x y
  exact realizes_test.mpr (fun (_ : Unit) w => h x w) () y

theorem tag_eval (A : Chan) (n : ℕ+) (x : A.X) (i : Fin n) (w : (tag A n).Y → ℝ) :
    avg ((tag A n).W (x,i)) w = avg (A.W x) (fun y => w (y,i)) :=
  push_avg _ _ _

theorem left_eval (A B : Chan) (x : A.X) (w : (plus A B).Y → ℝ) :
    avg ((plus A B).W (inl x)) w = avg (A.W x) (fun y => w (inl y)) :=
  push_avg _ _ _

theorem right_eval (A B : Chan) (x : B.X) (w : (plus A B).Y → ℝ) :
    avg ((plus A B).W (inr x)) w = avg (B.W x) (fun y => w (inr y)) :=
  push_avg _ _ _

theorem one_tag (A : Chan) : tag A 1 ≤ A ∧ A ≤ tag A 1 := by
  constructor
  · refine recode Prod.fst (fun y => (y,0)) ?_
    rintro ⟨x,i⟩ w
    have hi : i = 0 := by change Fin 1 at i; exact Fin.eq_zero i
    subst i
    exact tag_eval _ _ _ _ _
  · refine recode (fun x => (x,0)) Prod.fst ?_
    intro x w
    exact (tag_eval A 1 x 0 (w ∘ Prod.fst)).symm

def split {X : Type} {n : ℕ+} (u : X × Fin (n+1 : ℕ)) : X ⊕ (X × Fin n) :=
  Fin.cases (inl u.1) (fun i => inr (u.1,i)) u.2

def merge {X : Type} {n : ℕ+} : X ⊕ (X × Fin n) → X × Fin (n+1 : ℕ) :=
  Sum.elim (fun x => (x,0)) (fun xi => (xi.1,xi.2.succ))

theorem succ_tag (A : Chan) (n : ℕ+) :
    tag A (n+1) ≤ plus A (tag A n) ∧ plus A (tag A n) ≤ tag A (n+1) := by
  constructor
  · refine recode (split (n:=n)) (merge (n:=n)) ?_
    rintro ⟨x,i⟩ w
    rw [tag_eval]
    change Fin (n.val + 1) at i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (left_eval A (tag A n) x (w ∘ merge (n:=n))).symm
    · rw [show split (n:=n) (x,j.succ) = inr (x,j) by simp [split], right_eval, tag_eval]
      rfl
  · refine recode (merge (n:=n)) (split (n:=n)) ?_
    intro u w
    change A.X ⊕ (A.X × Fin n) at u
    cases u with
    | inl i => exact (left_eval _ _ _ _).trans (tag_eval A (n+1) i 0 (w ∘ split (n:=n))).symm
    | inr u =>
      obtain ⟨x,j⟩ := u
      rw [right_eval, tag_eval]
      change _ = avg ((tag A (n+1)).W (x,j.succ)) _
      rw [tag_eval]
      simp [Function.comp, split]

def Homogeneous (f : Chan → ℝ) := ∀ A (n : ℕ+), f (tag A n) = (n.val : ℝ)*f A

theorem mono_eq {f : Chan → ℝ} (hf : Monotone f) {A B : Chan} (h : A ≤ B ∧ B ≤ A) :
    f A = f B := le_antisymm (hf h.1) (hf h.2)

theorem additive_tag {f : Chan → ℝ} (hf : Monotone f) (ha : Additive f) :
    Homogeneous f := by
  intro A n
  induction n using PNat.recOn with
  | one => simpa using mono_eq hf (one_tag A)
  | succ n ih =>
    rw [mono_eq hf (succ_tag A n), ha, ih]
    change _ = ((n.val+1 : ℕ) : ℝ) * f A
    push_cast
    ring

theorem a_tag (A : Chan) (n : ℕ+) : (a (tag A n)).val = n.val * (a A).val := by
  have he := additive_tag low_M.1.1 low_M.2 A n
  rw [low_eq, low_eq] at he
  exact_mod_cast he

theorem r_tag : Homogeneous r := additive_tag r_mono r_plus

theorem b_tag_lower (A : Chan) (n : ℕ+) : (n.val : ℝ) * r A ≤ ((b (tag A n)).val : ℝ) :=
  (r_tag A n).ge.trans (r_le_b _)

theorem reference_bound {A : Chan} {n N : ℕ+} (h : tag A n ≤ J N) :
    (n.val : ℝ) * r A ≤ (N.val : ℝ) :=
  (b_tag_lower A n).trans (Nat.cast_le.mpr ((upper_iff _ _).mp h))

end Info.Scale
