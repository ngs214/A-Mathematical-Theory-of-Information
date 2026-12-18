import Information.RankPrivate
import Information.TablesTriOverlap

/-! The two incomparable supplements in the triangle. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes Info.Triangle
open scoped Classical Topology

def triangleErasure : Exp X := disclose (fun _ => 1/2) (fun _ => by norm_num)

lemma te_eq (i : X) (z : Option X) :
    (triangleErasure.W i).p z = if z = none then 1/2 else if z = some i then 1/2 else 0 := by
  unfold triangleErasure disclose
  dsimp
  split_ifs <;> norm_num

lemma ta_eq (i z : X) : (A.W i).p z = if z = i then 0 else 1/2 := by
  unfold A
  dsimp

lemma triangle_repeat (x y : X) (h : y ≠ x) : (A.W x).p y = 1/2 := by simp [A,h]

lemma triangle_local (y : X) : Equivalent (branch A.W y) A.W triangleErasure.W := by
  constructor
  · refine ⟨fun z : X => Info.Law.pure (if z = y then none else some (-y-z)),?_⟩
    intro x hx w
    have hn := (mem_S x y).mp hx
    change Option X at w
    change _ = ∑ z : X, (A.W x).p z *
      (Info.Law.pure (if z = y then none else some (-y-z))).p w
    rw [Fin.sum_univ_three,te_eq]
    simp only [ta_eq,Info.Law.pure]
    fin_cases x <;> fin_cases y <;> first | exact (hn rfl).elim | skip
    all_goals cases w with
      | none => simp (config := {decide := true})
      | some i => fin_cases i <;> simp (config := {decide := true})
  · refine ⟨fun w : Option X => Info.Law.pure (match w with | none => y | some z => -y-z),?_⟩
    intro x hx z
    have hn := (mem_S x y).mp hx
    change X at z
    change _ = ∑ w : Option X, (triangleErasure.W x).p w *
      (Info.Law.pure (match w with | none => y | some u => -y-u)).p z
    rw [Fintype.sum_option,Fin.sum_univ_three,ta_eq]
    simp only [te_eq,Info.Law.pure]
    fin_cases x <;> fin_cases y <;> first | exact (hn rfl).elim | skip
    all_goals fin_cases z <;> simp (config := {decide := true})

lemma triangle_incomparable : ¬dom A triangleErasure ∧ ¬dom triangleErasure A := by
  constructor
  · rintro ⟨D,hD⟩
    have hh := hD 0 (Set.mem_univ _) (some 0)
    obtain ⟨y,hy⟩ : ∃ y, 0 < (A.W 0).p y * (D y).p (some 0) := by
      by_contra! hn
      have hh' := sum_nonpos (s:=univ) fun y _ => hn y
      rw [← hh] at hh'
      norm_num [te_eq] at hh'
    have h := private_source hD (pos_of_mul_pos_right hy ((A.W 0).nonneg _))
    change X at y
    rcases enum y with rfl|rfl|rfl
    · have := h (show (1:X) ∈ branch A.W (0:X) by exact (mem_S _ _).mpr (by decide))
      simp (config := {decide := true}) [branch,te_eq] at this
    · have := h (show (2:X) ∈ branch A.W (1:X) by exact (mem_S _ _).mpr (by decide))
      simp (config := {decide := true}) [branch,te_eq] at this
    · have := h (show (1:X) ∈ branch A.W (2:X) by exact (mem_S _ _).mpr (by decide))
      simp (config := {decide := true}) [branch,te_eq] at this
  · intro h
    obtain ⟨y,hy⟩ := preserves_positive h (show positiveColumn triangleErasure.W from
      ⟨none,fun i => by norm_num [te_eq]⟩)
    have hh := hy y
    simp [A] at hh

theorem triangle_supplements :
    iso (joinE A A) (joinE A triangleErasure) ∧
    (∀ t, Bayes.increment A (joinE A A) t = Bayes.increment A (joinE A triangleErasure) t) ∧
    ¬dom A triangleErasure ∧ ¬dom triangleErasure A := by
  have h := (branch_cancellation A.W A.W triangleErasure.W).mpr triangle_local
  refine ⟨h,fun t => ?_,triangle_incomparable⟩
  have hv := le_antisymm ((order_eval _ _).mpr (show dom (joinE A triangleErasure) (joinE A A) from h.2) t)
    ((order_eval _ _).mpr (show dom (joinE A A) (joinE A triangleErasure) from h.1) t)
  exact congrArg (fun v => v - Bayes.eval A t) hv

lemma triangle_no_factor : (factors A J) = ∅ := by
  ext Q
  constructor
  · intro h
    have he := radius_vanish (Q:=Q) (D:=J) (A:=A) h
    rw [radius_triangle] at he
    norm_num at he
  · intro h
    exact h.elim

end Info.Rank
