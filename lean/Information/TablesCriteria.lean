import Information.TablesLoss

noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X Z : Type} [Fintype X] [Fintype Z]
variable {Y : Z → Type} [∀ z, Fintype (Y z)]
variable (p : Law (X × Z)) (W : Family X Y) (Q : Channel X (Table Y))

def prior (z : Z) (x : X) := p.p (x,z)

theorem prior_nn (z : Z) (x : X) : 0 ≤ prior p z x := p.nonneg _

def answerScore := ∑ z, score (prior p z) (W z)
def tableScore := ∑ z, score (prior p z) Q

/-- T is conditionally independent of X given Z and Y.
Conditional kernels on probability-zero events are unconstrained. -/
def Independent : Prop :=
  ∀ z, ∃ D : Channel (Y z) (Table Y), ∀ (x : X) (t : Table Y) (y : Y z),
    p.p (x,z) * (Q x).p t * (read Y z t).p y =
    p.p (x,z) * (W z x).p y * (D y).p t

def Coefficients : Prop :=
  ∃ c : Z → Table Y → ℝ, (∀ z t, 0 ≤ c z t) ∧
    (∀ z t, ∀ x ∈ support p z, (Q x).p t = c z t * (W z x).p (t z)) ∧
    ∀ z y, ∑ t : Table Y, (if t z = y then c z t else 0) = 1

variable {p W Q}

theorem score_bound (h : Feasible (support p) W Q) :
    answerScore p W ≤ tableScore p Q :=
  sum_le_sum fun z _ => score_mono (prior_nn p z) (h.common z)

theorem score_eq (h : Compatible (support p) W Q) :
    tableScore p Q = answerScore p W := by
  exact le_antisymm (sum_le_sum fun z _ => score_mono (prior_nn p z) (h z).2)
    (sum_le_sum fun z _ => score_mono (prior_nn p z) (h z).1)

theorem independent_compatible (h : Feasible (support p) W Q) (hi : Independent p W Q) :
    Compatible (support p) W Q := by
  intro z
  obtain ⟨D,hD⟩ := hi z
  refine ⟨h.common z,D,fun x hx t => ?_⟩
  have he : ∀ y, (Q x).p t * (read Y z t).p y = (W z x).p y * (D y).p t := by
    intro y
    apply mul_left_cancel₀ (show 0 < p.p (x,z) from hx).ne'
    rw [← mul_assoc,← mul_assoc,hD]
  simp_rw [← he]
  rw [← mul_sum,(read Y z t).total,mul_one]

theorem coeff_independent (h : Coefficients p W Q) : Independent p W Q := by
  obtain ⟨c,hc,he,ht⟩ := h
  intro z
  let R : Channel (Y z) (Table Y) := fun y =>
    ⟨fun t => if t z = y then c z t else 0,fun t => by dsimp only; split <;> simp [hc],ht z y⟩
  refine ⟨R,fun x t y => ?_⟩
  rcases (p.nonneg (x,z)).eq_or_lt with h|h
  · simp [← h]
  · rw [he z t x h]
    simp only [read,Law.pure,R]
    split
    · next eq => rw [eq]; ring
    · ring

theorem coeff_feasible (h : Coefficients p W Q) : Feasible (support p) W Q := by
  obtain ⟨c,hc,he,ht⟩ := h
  intro z x hx y
  calc
    _ = (∑ t : Table Y, if t z = y then c z t else 0) * (W z x).p y := by rw [ht,one_mul]
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [he z t x hx]
      simp only [read,Law.pure]
      split
      · next eq => rw [eq,mul_one]
      · simp

theorem coeff_of_eq [Nonempty X] (h : Feasible (support p) W Q)
    (he : tableScore p Q = answerScore p W) : Coefficients p W Q := by
  have eq : ∀ z, score (prior p z) Q = score (prior p z) (W z) := by
    intro z
    apply sub_eq_zero.mp
    apply all_zero (fun i => sub_nonneg.mpr (score_mono (prior_nn p i) (h.common i))) _ z
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr he
  have et : ∃ t, 0 < (Q (Classical.arbitrary X)).p t := by
    by_contra! h0
    have hl := sum_le_sum (s := univ) (fun t _ => h0 t)
    rw [Law.total,sum_const_zero] at hl
    norm_num at hl
  obtain ⟨base,_⟩ := et
  let fallback := fun (z : Z) (y : Y z) => Law.pure (Function.update base z y)
  choose R joint off using fun z => reconstruct (prior_nn p z) (h z) (eq z) (fallback z)
  refine ⟨fun z t => (R z (t z)).p t,fun z t => (R z _).nonneg t,?_,?_⟩
  · intro z t x hx
    have k := joint z x hx t (t z)
    simp only [read,Law.pure,if_true,mul_one] at k
    exact k.trans (mul_comm _ _)
  · intro z y
    rw [← (R z y).total]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t z = y
    · simp [ht]
    · rw [if_neg ht]
      symm
      apply off
      · simp [read,Law.pure,ht]
      · have ne : Function.update base z y ≠ t := by
          intro e
          apply ht
          rw [← e,Function.update_self]
        simp [fallback,Law.pure,ne]

/-- P5, four equivalent tests. The observation and each question have fixed alphabets. -/
theorem criteria (h : Feasible (support p) W Q) :
    (Compatible (support p) W Q ↔ Independent p W Q) ∧
    (Independent p W Q ↔ tableScore p Q = answerScore p W) ∧
    (tableScore p Q = answerScore p W ↔ Coefficients p W Q) := by
  haveI : Nonempty X := by
    by_contra! hem
    haveI : IsEmpty X := not_nonempty_iff.mp hem
    have htt := p.total
    simp at htt
  have fwd := fun he : tableScore p Q = answerScore p W => coeff_of_eq h he
  have rev := fun hi : Independent p W Q => independent_compatible h hi
  exact ⟨⟨fun hc => coeff_independent (fwd (score_eq hc)),rev⟩,
    ⟨fun hi => score_eq (rev hi),fun he => coeff_independent (fwd he)⟩,
    ⟨fwd,fun hc => score_eq (rev (coeff_independent hc))⟩⟩

def Attains (p : Law (X × Z)) (W : Family X Y) (Q : Channel X (Table Y)) :=
  Feasible (support p) W Q ∧
    ∀ Q', Feasible (support p) W Q' → tableScore p Q ≤ tableScore p Q'

theorem optimal_compatible (ha : Admits (support p) W) (h : Attains p W Q) :
    Compatible (support p) W Q ∧ Least (support p) W Q := by
  obtain ⟨Q',hf,hc⟩ := compatible_table.mp ha
  have he := le_antisymm ((h.2 _ hf).trans_eq (score_eq hc)) (score_bound h.1)
  have hk := (criteria h.1).1.mpr ((criteria h.1).2.1.mpr he)
  exact ⟨hk,hk.least⟩

theorem family_criterion :
    Admits (support p) W ↔ IsLeast {r | ∃ Q, Feasible (support p) W Q ∧ tableScore p Q = r}
        (answerScore p W) := by
  constructor
  · intro h
    obtain ⟨T,hf,hc⟩ := compatible_table.mp h
    refine ⟨⟨T,hf,score_eq hc⟩,?_⟩
    rintro _ ⟨Q',hf',rfl⟩
    exact score_bound hf'
  · rintro ⟨⟨T,hf,he⟩,_⟩
    exact compatible_table.mpr ⟨T,hf,(criteria hf).1.mpr ((criteria hf).2.1.mpr he)⟩

end Info.Tables
