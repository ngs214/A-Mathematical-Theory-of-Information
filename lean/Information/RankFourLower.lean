import Information.RankFourUpper

/-! Optimal decision values for each of the two witness priors. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology

lemma sum_pair (y : Pair) (f : Pt → ℝ) :
    ∑ x, (initial x).p y * f x = (f (endpoint y true) + f (endpoint y false)) / 3 := by
  have h (x : Pt) : (initial x).p y * f x =
      (if x = endpoint y true then f x / 3 else 0) + (if x = endpoint y false then f x / 3 else 0) := by
    simp only [initial,initial_iff]
    by_cases he : x = endpoint y true
    · simp [he,pairs_distinct]
      ring
    by_cases hh : x = endpoint y false <;> simp [he,hh,Ne.symm (pairs_distinct y)]
    ring
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

lemma col_val (s : Bool) (y : Pair) (o : Option Bool) (f : Pt → ℝ) :
    (∑ x, f x * (channel s x).p (y,o)) =
    ((answer s y.1 true).p o * f (endpoint y true) +
      (answer s y.1 false).p o * f (endpoint y false)) / 3 := by
  simp only [joint,mul_left_comm (f _) ((initial _).p _)]
  rw [sum_pair]
  simp only [(encode _ _).2,mul_comm]

lemma bpeak (f : Bool → ℝ) : peak f = max (f true) (f false) := by
  refine le_antisymm (peak_le _ ?_) (max_le (le_peak _ _) (le_peak _ _))
  intro b
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

def branchValue (s : Bool) (F : Pt → Bool → ℝ) (y : Pair) :=
  let u := endpoint y true
  let v := endpoint y false
  ((1-rate s y.1) * max (F u true + F v true) (F u false + F v false) +
    rate s y.1 * (max (F u true) (F u false) + max (F v true) (F v false))) / 3

lemma branch_bound (s : Bool) (F : Pt → Bool → ℝ) (y : Pair) :
    (∑ o, scoreCol F (column (rule s) (y,o))) = branchValue s F y := by
  change ∑ o, peak (fun b => ∑ x, F x b * (channel s x).p (y,o)) = _
  simp only [bpeak,col_val s y _ (fun x => F x _)]
  rw [Fintype.sum_option,Fintype.sum_bool]
  have hm (r a b : ℝ) (hr : 0 ≤ r) :
      max (r*a/3) (r*b/3) = r * max a b / 3 := by
    rw [mul_max_of_nonneg _ _ hr,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,
      max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3⁻¹)]
  simp (config := {decide := true}) only [answer,if_true,if_false,zero_mul,add_zero,zero_add,← mul_add]
  rw [hm _ _ _ (sub_nonneg.mpr (rate_nn _ _).2),hm _ _ _ (rate_nn _ _).1,
    hm _ _ _ (rate_nn _ _).1]
  unfold branchValue
  ring

lemma binary_value (s : Bool) (F : Pt → Bool → ℝ) :
    Bayes.value (channel s) F = ∑ y, branchValue s F y := by
  change Bayes.value (rule s).W F = _
  rw [← payoff_value,payoff]
  change ∑ w : Pair × Option Bool, scoreCol F (column (rule s) w) = _
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => branch_bound s F y

def color : MatrixTest Pt where
  U := Bool
  F x b := if x.1 = b then 1/4 else 0
  nonneg _ _ := by split <;> norm_num
  norm := by
    apply le_trans (b:=∑ _ : Pt, (1:ℝ)/4)
    · exact sum_le_sum fun x _ => peak_le _ fun b => by dsimp;split <;> norm_num
    norm_num

def indexWithinColor : MatrixTest Pt where
  U := Bool
  F x b := if x.1 = false ∧ x.2 = b then 1/2 else 0
  nonneg _ _ := by split <;> norm_num
  norm := by
    apply le_trans (b:=∑ x : Pt, if x.1 = false then (1:ℝ)/2 else 0)
    · exact sum_le_sum fun x _ => peak_le _ fun b => by dsimp;split_ifs <;> norm_num; tauto
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

theorem successes :
    Bayes.eval (rule true) color = 2/3 ∧ Bayes.eval (rule false) color = 7/9 ∧
    Bayes.eval (rule true) indexWithinColor = 1 ∧ Bayes.eval (rule false) indexWithinColor = 8/9 := by
  simp only [Bayes.eval,rule,color,indexWithinColor,binary_value,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_three,branchValue]
  norm_num [rate,endpoint,max_def,show (2:Dir) ≠ 0 by decide,show (2:Dir) ≠ 1 by decide]

theorem error_exact (s : Bool) : Bayes.err (rule s) (rule (!s)) = 1/9 := by
  apply le_antisymm (error_upper s)
  cases s
  · have h := (Bayes.exact_gain (rule false) (rule true)).2 (Set.mem_range_self indexWithinColor)
    rw [successes.2.2.1,successes.2.2.2] at h
    exact le_trans (by norm_num : (1:ℝ)/9 ≤ 1 - 8/9) h
  · have h := (Bayes.exact_gain (rule true) (rule false)).2 (Set.mem_range_self color)
    rw [successes.1,successes.2.1] at h
    exact le_trans (by norm_num : (1:ℝ)/9 ≤ 7/9 - 2/3) h

end Info.Rank.Four
