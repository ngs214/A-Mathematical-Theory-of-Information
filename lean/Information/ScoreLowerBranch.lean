import Information.Concentration
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale
variable {I X U : Type} [Fintype I] [Nonempty I] [Fintype X] [Fintype U] [Nonempty U]

/-- Tuple of branch inputs, one independent draw, and tagged output. -/
def visible (μ : Law I) (A : I → Chan) : Chan where
  X := ∀ i, (A i).X
  Y := Σ i, (A i).Y
  ny := ⟨⟨Classical.arbitrary I,Classical.choice (A _).ny⟩⟩
  W e := ⟨fun y => μ.p y.1 * ((A y.1).W (e y.1)).p y.2,
    fun y => mul_nonneg (μ.nonneg _) (Law.nonneg _ _),
    by rw [Fintype.sum_sigma]; simp [← mul_sum,Law.total]⟩

omit [Fintype U] [Nonempty U] in
theorem visible_gain (μ : Law I) (A : I → Chan) (F : X → U → ℝ)
    (e : X → (visible μ A).X) (d : (visible μ A).Y → U) :
    gain (visible μ A) F e d = ∑ i, μ.p i *
      gain (A i) F (fun x => e x i) (fun y => d ⟨i,y⟩) := by
  unfold gain avg visible
  simp only [Fintype.sum_sigma,Function.comp_apply,mul_assoc,mul_sum]
  rw [sum_comm]

/-- Equation branch-value, allowing signed payoffs and zero branch weights. -/
theorem visible_value (μ : Law I) (A : I → Chan) (F : X → U → ℝ) :
    value (visible μ A) F = ∑ i, μ.p i * value (A i) F := by
  apply le_antisymm
  · obtain ⟨e,d,he⟩ := achieve (visible μ A) F
    rw [he,visible_gain]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gain_le _ _ _ _) (μ.nonneg i)
  · choose e d he using fun i => achieve (A i) F
    have k := gain_le (visible μ A) F (fun x i => e i x) (fun y => d y.1 y.2)
    rw [visible_gain] at k
    simpa only [he] using k

theorem visible_pm (μ : Law I) (A : I → Chan) (m : ℕ+) :
    pm (visible μ A) m = ∑ i, μ.p i * pm (A i) m :=
  visible_value μ A (Symmetry.supportReward (idChan (Fin m)))

theorem visible_mass (μ : Law I) (A : I → Chan) (k : ℕ) :
    mass (visible μ A) k = ∑ i, μ.p i * mass (A i) k := by
  simp only [mass,survival,visible_pm,mul_sub,sum_sub_distrib]

theorem visible_prob (μ : Law I) (A : I → Chan) (S : Set ℕ) :
    prob (visible μ A) S = ∑ i, μ.p i * prob (A i) S := by
  have hp (i : I) : HasSum (fun k => if k ∈ S then mass (A i) k else 0) (prob (A i) S) :=
    (Summable.of_nonneg_of_le (fun k => by split <;> simp [mass_nonneg])
      (fun k => by split <;> simp [mass_nonneg]) (law_total (A i)).summable).hasSum
  apply HasSum.tsum_eq
  apply (hasSum_sum fun i _ => (hp i).mul_left (μ.p i)).congr_fun
  intro k
  by_cases hk : k ∈ S <;> simp [visible_mass,hk]

def toss (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : Law Bool where
  p b := if b then q else 1-q
  nonneg b := by cases b; exact sub_nonneg.mpr hq.2; exact hq.1
  total := by simp [Fintype.sum_bool]

def random (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (A B : Chan) :=
  visible (toss q hq) (fun i => if i then B else A)

theorem random_value (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (A B : Chan) (F : X → U → ℝ) :
    value (random q hq A B) F = (1-q) * value A F + q * value B F := by
  simp [random,visible_value,toss,Fintype.sum_bool,add_comm]

theorem random_pm (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (A B : Chan) (m : ℕ+) :
    pm (random q hq A B) m = (1-q) * pm A m + q * pm B m :=
  random_value q hq A B (Symmetry.supportReward (idChan (Fin m)))

end Info.Scale
