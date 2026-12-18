import Information.RankFourPost

/-! Exact finite means for all six entries of the disclosure table. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {U : Type}

def expected (s : Bool) (g : Pt → Pair → Option Bool → ℝ) :=
  ∑ x, prior.p x * ∑ y, ∑ o, (channel s x).p (y,o) * g x y o

def cmi (s : Bool) (g : Pt → U) := expected s (gain s g)

lemma weighted_gain (s : Bool) (g : Pt → U) (x : Pt) (y : Pair) :
    ∑ o, (channel s x).p (y,o) * gain s g x y o =
    (initial x).p y * (rate s y.1 * changes g y) := by
  calc
    _ = ∑ o, (channel s x).p (y,o) * (if o = none then 0 else changes g y) := by
      refine sum_congr rfl fun o _ => ?_
      rcases ((channel s x).nonneg (y,o)).eq_or_lt with he|he
      · simp [← he]
      rw [gain_live _ _ _ _ _ he]
    _ = _ := by
      rw [Fintype.sum_option]
      simp [joint,answer,← mul_sum,← sum_mul,mul_assoc]

lemma cmi_formula (s : Bool) (g : Pt → U) :
    cmi s g = ∑ y, (1:ℝ)/6 * (rate s y.1 * changes g y) := by
  simp only [cmi,expected,weighted_gain,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,← sum_mul]
  exact congrArg (fun a => a * rate s y.1 * changes g y) (pair_marginal y)

theorem table_four :
    cmi true id = 1/3 ∧ cmi false id = 1/3 ∧
    cmi true Prod.fst = 0 ∧ cmi false Prod.fst = 2/9 ∧
    cmi true Prod.snd = 1/3 ∧ cmi false Prod.snd = 2/9 := by
  simp only [cmi_formula,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three]
  norm_num [changes,rate,endpoint,show (2:Dir) ≠ 0 by decide,show (2:Dir) ≠ 1 by decide]

lemma joint_marginal (s : Bool) (x : Pt) (y : Pair) :
    ∑ o, (channel s x).p (y,o) = (initial x).p y := by
  simp [joint,← mul_sum,Info.Law.total]

lemma point_law (s : Bool) (x : Pt) (f : ℝ → ℝ) :
    ∑ y, ∑ o, (channel s x).p (y,o) * f (gain s id x y o) =
      2/3 * f 0 + 1/3 * f 1 := by
  calc
    _ = ∑ y, ((initial x).p y * f 0 + (∑ b, (channel s x).p (y,some b)) * (f 1 - f 0)) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← joint_marginal s x y,Fintype.sum_option,Fintype.sum_option]
      have hh (o : Option Bool) : (channel s x).p (y,o) * f (gain s id x y o) =
          (channel s x).p (y,o) * (if o = none then f 0 else f 1) := by
        rcases ((channel s x).nonneg (y,o)).eq_or_lt with he|he
        · simp [← he]
        rw [gain_live _ _ _ _ _ he]
        simp [changes,pairs_distinct,apply_ite f]
      simp [hh,← sum_mul]
      ring
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,(initial x).total,disclosure_chance]
      ring

lemma branch_mean (s : Bool) (g : Pt → Pair → Option Bool → ℝ) :
    expected s g = ∑ y, ∑ b,
      ((1-rate s y.1) * g (endpoint y b) y none +
        rate s y.1 * g (endpoint y b) y (some b)) / 12 := by
  simp only [expected,joint,mul_sum,← mul_assoc,← four_reverse]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let f := fun x => ∑ o, (answer s y.1 (inside x y.1)).p o * g x y o
  have e : ∑ x, ∑ o, input.p y * (drawn y).p x * (answer s y.1 (inside x y.1)).p o * g x y o =
      ∑ x, 1/4 * ((initial x).p y * f x) := by
    simp only [f,four_reverse,prior,mul_sum,mul_assoc]
  rw [e,← mul_sum,sum_pair,Fintype.sum_bool]
  have he (b : Bool) : f (endpoint y b) =
      (1-rate s y.1) * g (endpoint y b) y none + rate s y.1 * g (endpoint y b) y (some b) := by
    unfold f
    rw [Fintype.sum_option,(encode y b).2]
    simp [answer,ite_mul]
  rw [he,he]
  ring

end Info.Rank.Four
