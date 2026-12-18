import Information.AggMonotone
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs
open Bayes Tables

variable {X : Type} [Fintype X] {F : Exp X → ℝ}

theorem Param.affine (p : Param X) : Affine (formula p.t p.states) := by
  intro q hq P Q
  unfold formula transform mix
  rw [Fintype.sum_sum_type,mul_sum,mul_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun y _ => p.scale hq.1 (col_nn P y))
    (sum_congr rfl fun y _ => p.scale (sub_nonneg.mpr hq.2) (col_nn Q y))

theorem Param.erase (p : Param X) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    formula p.t p.states (U s) = s := by
  rw [U,dif_pos hs]
  unfold formula transform fill
  rw [Fintype.sum_sum_type,Fintype.sum_unique,sum_eq_zero,add_zero]
  · exact p.const hs.1
  intro j _
  have e : (fun i => if j = i then 1 - s else 0) = (1-s) • atom j := by
    funext i
    by_cases h : j = i <;> simp [atom,h]
  have ha : NN (atom j) := by intro i; unfold atom; split <;> simp
  change p.val (fun i => if j = i then 1-s else 0) = 0
  rw [e,p.scale (sub_nonneg.mpr hs.2) ha,p.atom_zero,mul_zero]

theorem Param.score (p : Param X) : Score (formula p.t p.states) where
  bound P := ⟨sum_nonneg fun y _ => p.nn (col_nn P y),
    p.bounded (col P) (col_nn P) (fun i => (P.W i).total.le)⟩
  invariant P Q h := le_antisymm (p.monotone _ _ h.1) (p.monotone _ _ h.2)
  product P Q := by
    unfold formula transform Bayes.prod
    rw [Fintype.sum_prod_type,sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      p.mul (col_nn P y) (col_nn Q z)
  half := p.erase (by constructor <;> norm_num)

variable [Nonempty X] {q : ℝ} {hq : q ∈ Set.Icc (0:ℝ) 1}

theorem criterion (h : Score F) (h₀ : 0 < q) (h₁ : q < 1) :
    (Local F q hq ↔ Dilution F q hq) ∧
    (Dilution F q hq ↔ Affine F) ∧
    (Affine F ↔ ∃! p, represents F p) := by
  have a : (∃! p, represents F p) → Affine F := by
    rintro ⟨p,hp,_⟩
    rw [show F = _ from hp]
    exact p.affine
  have b : Affine F → Dilution F q hq := fun e => e.dilutes q hq
  have c : Dilution F q hq → Local F q hq := fun e => e.local_cond h
  have d : Local F q hq → ∃! p, represents F p := fun e => e.representation h h₀ h₁
  exact ⟨⟨b ∘ a ∘ d,c⟩,⟨a ∘ d ∘ c,b⟩,⟨d ∘ c ∘ b,a⟩⟩

/-- P6. A tie preserved under dilution at one interior probability. -/
theorem single_dilution (h : Score F) (h₀ : 0 < q) (h₁ : q < 1) :
    (Dilution F q hq ↔ ∃! p, represents F p) ∧
    (Dilution F q hq → Affine F) ∧
    (Dilution F q hq → ∀ P Q : Exp X, Supplies Set.univ P.W Q.W → F P ≤ F Q) := by
  obtain ⟨_,a,b⟩ := criterion (hq := hq) h h₀ h₁
  refine ⟨a.trans b,a.mp,?_⟩
  intro d
  obtain ⟨p,e,_⟩ := (a.trans b).mp d
  rw [show F = _ from e]
  exact p.monotone

/-- C10 with P6 assumptions, recovering one unique parameter pair. -/
theorem boundary_test (h : Score F) (h₀ : 0 < q) (h₁ : q < 1) (d : Dilution F q hq) :
    ∃! p, represents F p ∧
    (∀ x, p.t.p x = -logb 2 (F (probe x (1/2) (by norm_num) (by norm_num)))) ∧
    ((∀ P, F P = Rank.hell P.W p.t.p) ↔
      ∀ x, F (probe x (1/2) (by norm_num) (by norm_num)) = 1 →
        F (probe x 0 le_rfl zero_le_one) = 1) := by
  obtain ⟨p,hp,u⟩ := (single_dilution h h₀ h₁).1.mp d
  exact ⟨p,⟨hp,probe_recover hp,finite_boundary hp⟩,fun _ k => u _ k.1⟩

end Info.Obs
