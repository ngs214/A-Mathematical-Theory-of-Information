import Information.RankFinite

/-! The optimizations in D3 specialize to the binary tests of T5. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p : Law X) (K : Channel X Y)

def output : Info.Law Y := ⟨mass p.mass K, mass_nn (source_nn p) K, total_mass p K⟩

def bern (x : ℝ) (hx : 0 < x ∧ x < 1) : Law Bool where
  mass b := if b then x else 1-x
  pos b := by cases b; exact sub_pos.mpr hx.2; exact hx.1
  total := by simp [Fintype.sum_bool]

def marks {a : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (y : {y // 0 < (output p K).p y}) :=
  bern (proj a (posterior p.mass K y.1)) (proj_in ha (posterior_simplex p K y.1 y.2.ne'))

lemma mark_joint {a : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (y : {y // 0 < (output p K).p y}) :
    (output p K).p y.1 * marks p K ha y true = ∑ i, p i * (K i).p y.1 * a i := by
  change mass p.mass K y.1 * proj a (posterior p.mass K y.1) = _
  rw [proj,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_comm (a i), ← mul_assoc, mass_post (source_nn p)]

lemma bern_best (x : ℝ) (hx : 0 < x ∧ x < 1) : best (bern x hx) = max x (1-x) := by
  refine le_antisymm ?_ (max_le (le_best (bern x hx) true) (le_best (bern x hx) false))
  unfold best
  cases winner (bern x hx)
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma binary_inf_opt {a : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) :
    U (restrictLaw (output p K)) (marks p K ha) (-1) = -logb 2 (binarySuccess p K a) := by
  rw [all_order_sup, if_neg (lt_irrefl _), abs_neg, abs_one, div_one, minEntropy, Law.mean]
  simp only [marks,bern_best]
  exact congrArg (fun z => -logb 2 z) (support_sum (output p K)
    (fun y => max (proj a (posterior p.mass K y)) (1 - proj a (posterior p.mass K y))))

lemma bern_H (x : ℝ) (hx : 0 < x ∧ x < 1) :
    (bern x hx).mean (fun i => -logb 2 (bern x hx i)) = binaryH x := by
  simp [Law.mean,bern,Fintype.sum_bool,binaryH]
  ring

lemma bern_V (x : ℝ) (hx : 0 < x ∧ x < 1) {q : ℝ} (_hq : 0 < q) :
    V (bern x hx) (1/q-1) = powerProfile q x := by
  simp [V, psum, powerProfile, bern, Fintype.sum_bool, show 1+(1/q-1) = 1/q by ring]

lemma binary_finite_opt {a : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    {q : ℝ} (hq : 0 < q) :
    U (restrictLaw (output p K)) (marks p K ha) (1/q-1) = binaryFinite p K q a := by
  rw [all_order_sup, if_pos (by linarith [one_div_pos.mpr hq]), arimoto, binaryFinite]
  by_cases e : q = 1
  · subst q
    simp only [one_div, inv_one, sub_self, if_true, marks, bern_H]
    rw [Law.mean]
    exact support_sum (output p K) (fun y => binaryH (proj a (posterior p.mass K y)))
  have h0 : 1/q-1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hq.ne').mp (Ne.symm e))
  rw [if_neg h0, if_neg e, Law.mean]
  simp only [marks, fun x hx => bern_V x hx hq]
  exact congrArg (fun z => logb 2 z / (1/q-1))
    (support_sum (output p K) (fun y => powerProfile q (proj a (posterior p.mass K y))))

end Info.Rank
