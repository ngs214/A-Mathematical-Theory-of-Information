import Information.TablesCriteria

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Tables

variable {X Z U : Type} [Fintype X] [Fintype Z] [Fintype U]
variable {Y : Z → Type} [∀ z, Fintype (Y z)]

theorem post_le_one {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (K : Channel X U) (u : U) (x : X) :
    posterior p K u x ^ 2 ≤ 1 := by
  have h : 0 ≤ posterior p K u x :=
    div_nonneg (mul_nonneg (hp x) ((K x).nonneg u)) (mass_nn hp K u)
  have hl : posterior p K u x ≤ 1 := by
    rcases (mass_nn hp K u).eq_or_lt with he|he
    · simp [posterior,← he]
    exact (div_le_one he).mpr (mass_ge hp K u x)
  exact pow_le_one₀ h hl

theorem score_cont {R : Type} [TopologicalSpace R] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (K : R → Channel X U) (hK : ∀ x u, Continuous (fun r => (K r x).p u)) :
    Continuous (fun r => score p (K r)) := by
  unfold score
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun u _ => ?_
  have hc : Continuous (fun r => mass p (K r) u) :=
    continuous_finset_sum _ fun y _ => continuous_const.mul (hK y u)
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : mass p (K r) u = 0
  · unfold ContinuousAt
    dsimp only
    rw [h,zero_mul]
    apply squeeze_zero (fun _ => mul_nonneg (mass_nn hp _ u) (sq_nonneg _))
      (fun r => mul_le_of_le_one_right (mass_nn hp (K r) u) (post_le_one hp (K r) u x))
    simpa only [h] using hc.continuousAt (x := r) |>.tendsto
  · apply hc.continuousAt.mul
    apply ContinuousAt.pow
    exact (continuousAt_const.mul (hK x u).continuousAt).div hc.continuousAt h

def constraints (p : Law (X × Z)) (W : Family X Y) : Set (X → Table Y → ℝ) :=
  {r | ∀ x, r x ∈ stdSimplex ℝ (Table Y)} ∩
  {r | ∀ z, ∀ x ∈ support p z, ∀ y : Y z, (W z x).p y =
      ∑ t, r x t * (read Y z t).p y}

theorem constraints_compact (p : Law (X × Z)) (W : Family X Y) :
    IsCompact (constraints p W) := by
  refine (isCompact_pi_infinite (fun _ => isCompact_stdSimplex (Table Y))).inter_right ?_
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  apply isClosed_iInter
  intro y
  exact isClosed_eq continuous_const (continuous_finset_sum _ fun t _ =>
    ((continuous_apply t).comp (continuous_apply x)).mul continuous_const)

def kernel {p : Law (X × Z)} {W : Family X Y} (r : constraints p W) :
    Channel X (Table Y) := fun x => ⟨r.val x,(r.property.1 x).1,(r.property.1 x).2⟩

def points {p : Law (X × Z)} {W : Family X Y} {Q : Channel X (Table Y)}
    (h : Feasible (support p) W Q) : constraints p W :=
  ⟨fun x => (Q x).p,fun x => ⟨(Q x).nonneg,(Q x).total⟩,h⟩


theorem minimum (p : Law (X × Z)) (W : Family X Y) :
    ∃ Q, Attains p W Q := by
  letI : CompactSpace (constraints p W) := isCompact_iff_compactSpace.mp (constraints_compact p W)
  obtain ⟨Q,hQ⟩ := feasible_nonempty (support p) W
  have ct (x : X) (t : Table Y) : Continuous (fun r : constraints p W => r.val x t) :=
    (continuous_apply t).comp ((continuous_apply x).comp continuous_subtype_val)
  have hc : Continuous (fun r : constraints p W => tableScore p (kernel r)) := by
    unfold tableScore
    apply continuous_finset_sum
    intro z _
    exact score_cont (R := constraints p W) (U := Table Y) (prior_nn p z) (kernel (p := p) (W := W)) ct
  obtain ⟨r,_,hr⟩ := (isCompact_univ (X := constraints p W)).exists_isMinOn
    (f := fun r => tableScore p (kernel r)) ⟨points hQ,Set.mem_univ _⟩ hc.continuousOn
  refine ⟨kernel r,r.property.2,?_⟩
  intro Q' h
  have he : kernel (points h) = Q' := by
    funext x
    rfl
  have hk : tableScore p (kernel r) ≤ tableScore p (kernel (points h)) :=
    @hr (points h) (Set.mem_univ _)
  rw [he] at hk
  exact hk

end Info.Tables
