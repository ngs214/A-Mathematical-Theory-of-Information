import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Comparison with reference objects. U ≤ V means V can substitute for U. -/
noncomputable section
namespace Info.Scale
universe u v
variable {X : Type u} {D : Type v} [Preorder X]

structure Ref (X : Type u) (D : Type v) [Preorder X] where
  J : D → X
  t : D → ℝ
  ord : ∀ i j, J i ≤ J j ↔ t i ≤ t j
  below : ∀ U, ∃ i, J i ≤ U
  above : ∀ U, ∃ i, U ≤ J i

theorem blend_exists {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, (1-q)*a + q*b = z := by
  rcases (ha.trans hb).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have hp := sub_pos.mpr h
  refine ⟨(z-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

def blend (f g : X → ℝ) (q : ℝ) (x : X) := (1-q)*f x + q*g x

namespace Ref
variable (R : Ref X D)
def lowerSet (U : X) : Set ℝ := {z | ∃ i, R.J i ≤ U ∧ R.t i = z}
def upperSet (U : X) : Set ℝ := {z | ∃ i, U ≤ R.J i ∧ R.t i = z}
def low (U : X) := sSup (R.lowerSet U)
def high (U : X) := sInf (R.upperSet U)
def Cal (f : X → ℝ) : Prop := Monotone f ∧ ∀ i, f (R.J i) = R.t i

theorem lower_nonempty (U : X) : (R.lowerSet U).Nonempty := by
  obtain ⟨i, h⟩ := R.below U
  exact ⟨_, i, h, rfl⟩

theorem upper_nonempty (U : X) : (R.upperSet U).Nonempty := by
  obtain ⟨i, h⟩ := R.above U
  exact ⟨_, i, h, rfl⟩

theorem lower_bdd (U : X) : BddAbove (R.lowerSet U) := by
  obtain ⟨j, h⟩ := R.above U
  refine ⟨R.t j, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact (R.ord i j).mp (hi.trans h)

theorem upper_bdd (U : X) : BddBelow (R.upperSet U) := by
  obtain ⟨i, h⟩ := R.below U
  refine ⟨R.t i, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact (R.ord i j).mp (h.trans hj)

theorem low_cal : R.Cal R.low := by
  constructor
  · intro U V h
    apply csSup_le_csSup (R.lower_bdd V) (R.lower_nonempty U)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans h, rfl⟩
  · intro i
    refine le_antisymm (csSup_le (R.lower_nonempty _) ?_)
      (le_csSup (R.lower_bdd _) ⟨i, le_rfl, rfl⟩)
    rintro _ ⟨j, h, rfl⟩
    exact (R.ord j i).mp h

theorem high_cal : R.Cal R.high := by
  constructor
  · intro U V h
    apply csInf_le_csInf (R.upper_bdd U) (R.upper_nonempty V)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, h.trans hi, rfl⟩
  · intro i
    refine le_antisymm (csInf_le (R.upper_bdd _) ⟨i, le_rfl, rfl⟩)
      (le_csInf (R.upper_nonempty _) ?_)
    rintro _ ⟨j, h, rfl⟩
    exact (R.ord i j).mp h

theorem cal_bounds (U : X) {f : X → ℝ} (hf : R.Cal f) :
    f U ∈ Set.Icc (R.low U) (R.high U) := by
  constructor
  · apply csSup_le (R.lower_nonempty U)
    rintro _ ⟨i, hi, rfl⟩
    exact (hf.2 i).symm.le.trans (hf.1 hi)
  · apply le_csInf (R.upper_nonempty U)
    rintro _ ⟨i, hi, rfl⟩
    exact (hf.1 hi).trans (hf.2 i).le

theorem blend_cal {f g : X → ℝ} {q : ℝ} (hf : R.Cal f) (hg : R.Cal g)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : R.Cal (blend f g q) := by
  constructor
  · intro U V h
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.1 h) (sub_nonneg.mpr hq.2))
      (mul_le_mul_of_nonneg_left (hg.1 h) hq.1)
  · intro i
    rw [blend, hf.2, hg.2]
    ring

/-- L7, first statement. -/
theorem interval (U : X) :
    {z | ∃ f, R.Cal f ∧ f U = z} = Set.Icc (R.low U) (R.high U) := by
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact R.cal_bounds U hf
  · intro h
    obtain ⟨q, hq, e⟩ := blend_exists h.1 h.2
    exact ⟨_, R.blend_cal R.low_cal R.high_cal hq, e⟩

def Compares (U : X) := ∀ i, R.J i ≤ U ∨ U ≤ R.J i
def Agrees (U : X) := ∀ f g, R.Cal f → R.Cal g → f U = g U
def Equivalent (U : X) := ∃ i, R.J i ≤ U ∧ U ≤ R.J i
def Attained (U : X) := R.low U ∈ R.lowerSet U ∧ R.high U ∈ R.upperSet U

theorem agreement (U : X) : R.Agrees U ↔ R.low U = R.high U := by
  constructor
  · exact fun h => h _ _ R.low_cal R.high_cal
  · intro h f g hf hg
    have hf' := R.cal_bounds U hf
    have hg' := R.cal_bounds U hg
    exact le_antisymm (hf'.2.trans (h.ge.trans hg'.1)) (hg'.2.trans (h.ge.trans hf'.1))

theorem gap {U : X} {i : D} (hi : R.t i ∈ Set.Ioo (R.low U) (R.high U)) :
    ¬ (R.J i ≤ U ∨ U ≤ R.J i) := by
  rintro (h | h)
  · exact not_le_of_gt hi.1 (le_csSup (R.lower_bdd U) ⟨i, h, rfl⟩)
  · exact not_le_of_gt hi.2 (csInf_le (R.upper_bdd U) ⟨i, h, rfl⟩)

/-- L7, second statement. Only density between the endpoints is used. -/
theorem criterion (U : X) (ha : R.Attained U)
    (hd : R.low U < R.high U → ∃ i, R.t i ∈ Set.Ioo (R.low U) (R.high U)) :
    (R.Compares U ↔ R.low U = R.high U) ∧
    (R.Agrees U ↔ R.low U = R.high U) ∧
    (R.Equivalent U ↔ R.low U = R.high U) := by
  have ce : R.Compares U → R.low U = R.high U := by
    intro h
    rcases (R.cal_bounds U R.low_cal).2.eq_or_lt with e | lt
    · exact e
    obtain ⟨i, hi⟩ := hd lt
    exact (R.gap hi (h i)).elim
  have er : R.low U = R.high U → R.Equivalent U := by
    intro e
    obtain ⟨⟨i, hi, ti⟩, ⟨j, hj, tj⟩⟩ := ha
    exact ⟨i, hi, hj.trans ((R.ord j i).mpr (tj.trans (e.symm.trans ti.symm)).le)⟩
  have rc : R.Equivalent U → R.Compares U := by
    rintro ⟨i, hi, hu⟩ j
    rcases le_total (R.t j) (R.t i) with h|h
    · exact Or.inl (((R.ord j i).mpr h).trans hi)
    · exact Or.inr (hu.trans ((R.ord i j).mpr h))
  exact ⟨⟨ce, rc ∘ er⟩, R.agreement U, ⟨ce ∘ rc, er⟩⟩

theorem dense_gap (U : X) (I : Set ℝ) (hl : R.low U ∈ I) (hu : R.high U ∈ I)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x < y → ∃ i, R.t i ∈ Set.Ioo x y) :
    R.low U < R.high U → ∃ i, R.t i ∈ Set.Ioo (R.low U) (R.high U) :=
  hd _ hl _ hu

end Ref
end Info.Scale
