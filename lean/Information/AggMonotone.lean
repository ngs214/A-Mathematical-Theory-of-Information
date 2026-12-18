import Information.AggRepresentation
import Mathlib.Analysis.MeanInequalities
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs
open Bayes Tables

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {a b : Col X}

namespace Param

def val (p : Param X) := gated p.t p.states

theorem nn (p : Param X) (ha : NN a) : 0 ≤ p.val a := by
  unfold val gated
  split
  · exact prod_nonneg fun i _ => rpow_nonneg (ha i) _
  · exact le_rfl

theorem mul (p : Param X) (ha : NN a) (hb : NN b) : p.val (a*b) = p.val a * p.val b := by
  have he : (∀ i ∈ p.states, 0 < (a*b) i) ↔
      (∀ i ∈ p.states, 0 < a i) ∧ (∀ i ∈ p.states, 0 < b i) := by
    constructor
    · intro h
      exact ⟨fun i hi => pos_of_mul_pos_left (h i hi) (hb i),
        fun i hi => pos_of_mul_pos_right (h i hi) (ha i)⟩
    · exact fun h i hi => mul_pos (h.1 i hi) (h.2 i hi)
  unfold val gated
  rw [if_congr he rfl rfl]
  by_cases h : ∀ i ∈ p.states, 0 < a i
  · by_cases k : ∀ i ∈ p.states, 0 < b i
    · rw [if_pos ⟨h,k⟩,if_pos h,if_pos k,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => mul_rpow (ha i) (hb i)
    · simp [k]
  · simp [h]

theorem const (p : Param X) {s : ℝ} (hs : 0 ≤ s) : p.val (fun _ => s) = s := by
  unfold val gated
  rcases hs.eq_or_lt with e|e
  · rw [← e,if_neg]
    obtain ⟨i,hi⟩ := p.two.nonempty
    exact fun he => lt_irrefl _ (he i hi)
  rw [if_pos (fun _ _ => e),← rpow_sum_of_pos e,p.t.total,rpow_one]

theorem scale (p : Param X) {s : ℝ} (hs : 0 ≤ s) (ha : NN a) :
    p.val (s • a) = s * p.val a := by
  change p.val ((fun _ => s) * a) = _
  rw [p.mul (fun _ => hs) ha,p.const hs]

theorem atom_zero (p : Param X) (x : X) : p.val (atom x) = 0 := by
  obtain ⟨i,hi,hne⟩ := p.two.exists_ne x
  unfold val gated
  rw [if_neg]
  intro h
  simpa [atom,Ne.symm hne] using h i hi

theorem bounded (p : Param X) (A : Y → Col X) (hA : ∀ y, NN (A y))
    (hu : ∀ i, ∑ y, A y i ≤ 1) : ∑ y, p.val (A y) ≤ 1 := by
  have am : ∀ y, p.val (A y) ≤ ∑ i, p.t.p i * A y i := by
    intro y
    unfold val gated
    split
    · exact geom_mean_le_arith_mean_weighted univ p.t.p (A y) (fun i _ => p.t.nonneg i)
        p.t.total (fun i _ => hA y i)
    · exact sum_nonneg fun i _ => mul_nonneg (p.t.nonneg i) (hA y i)
  refine (sum_le_sum fun y _ => am y).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  exact Law.avg_le p.t _ hu

theorem merge (p : Param X) (A : Y → Col X) (hA : ∀ y, NN (A y)) :
    ∑ y, p.val (A y) ≤ p.val (∑ y, A y) := by
  let u := ∑ y, A y
  have hu : NN u := by
    intro i
    simp only [u,Finset.sum_apply]
    exact sum_nonneg fun y _ => hA y i
  let B := fun y => A y / u
  have hB : ∀ y, NN (B y) := fun y i => div_nonneg (hA y i) (hu i)
  have he : ∀ y, A y = B y * u := by
    intro y
    funext i
    change A y i = A y i / u i * u i
    by_cases h : u i = 0
    · have e : A y i ≤ u i := by
        simp only [u,Finset.sum_apply]
        exact single_le_sum (fun j _ => hA j i) (mem_univ y)
      rw [le_antisymm (e.trans_eq h) (hA y i),zero_div,zero_mul]
    exact (div_mul_cancel₀ _ h).symm
  have hb : ∑ y, p.val (B y) ≤ 1 := by
    apply p.bounded B hB
    intro i
    simp only [B,Pi.div_apply,← sum_div,u,Finset.sum_apply]
    by_cases e : (∑ y, A y i) = 0
    · simp [e]
    rw [div_self e]
  have hk : ∀ y, p.val (A y) = p.val (B y) * p.val u :=
    fun y => (congrArg p.val (he y)).trans (p.mul (hB y) hu)
  simp_rw [hk]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (p.nn hu) hb

theorem monotone (p : Param X) (P Q : Exp X) (e : Supplies Set.univ P.W Q.W) :
    formula p.t p.states P ≤ formula p.t p.states Q := by
  obtain ⟨D,hD⟩ := e
  let A : Q.Y → P.Y → Col X := fun z y => (D y).p z • col P y
  have ha : ∀ z y, NN (A z y) := fun z y i => mul_nonneg ((D y).nonneg z) (col_nn P y i)
  have he : ∀ z, col Q z = ∑ y, A z y := by
    intro z
    funext i
    simp only [col,hD i (Set.mem_univ i),A,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change (∑ y, p.val (col P y)) ≤ ∑ z, p.val (col Q z)
  simp_rw [he]
  refine le_trans ?_ (sum_le_sum fun z _ => p.merge (A z) (ha z))
  rw [sum_comm]
  simp only [A,fun y z => p.scale ((D y).nonneg z) (col_nn P y),← sum_mul,Law.total,one_mul,le_refl]

end Param
end Info.Obs
