import Information.RankFour

/-! Simulation for the two disclosure rules. Conditional on an erasure,
    draw a fair endpoint, then run the target rule. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology

def randomEndpoint (s : Bool) (d : Dir) : Info.Law (Option Bool) :=
  ⟨fun o => ((answer s d true).p o + (answer s d false).p o)/2,
   fun o => div_nonneg (add_nonneg (Info.Law.nonneg _ _) (Info.Law.nonneg _ _)) (by norm_num),
   by rw [← sum_div,sum_add_distrib,Info.Law.total,Info.Law.total]; norm_num⟩

def repair (s : Bool) (d : Dir) : Channel (Option Bool) (Option Bool)
  | none => randomEndpoint (!s) d
  | some b => answer (!s) d b

def simulate (s : Bool) : Channel Report Report :=
  fun u => (Info.Law.pure u.1).prod (repair s u.1.1 u.2)

lemma simulated (s : Bool) (x : Pt) (y : Pair) (o : Option Bool) :
    (Tables.post (channel s) (simulate s) x).p (y,o) =
    (initial x).p y * (Tables.post (report s y) (repair s y.1) x).p o := by
  simp only [Tables.post,Fintype.sum_prod_type,simulate,Info.Law.prod,Info.Law.pure,joint,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,if_true,
    report,mul_sum,mul_assoc]

def missed (s : Bool) (d : Dir) := (1 - rate s d) * rate (!s) d

lemma local_error (s : Bool) (x : Pt) (y : Pair) :
    TV (report (!s) y x) (Tables.post (report s y) (repair s y.1) x) = missed s y.1 / 2 := by
  rw [tv_common,common_eq,Fintype.sum_option]
  simp only [report,Tables.post,Fintype.sum_option,Fintype.sum_bool,repair,randomEndpoint,answer,missed]
  cases s <;> cases he : inside x y.1 <;> by_cases h : y.1 = 0 <;> norm_num [rate,h,max_def,show some true ≠ none by decide,show some false ≠ none by decide]

lemma missing_rate (s : Bool) (x : Pt) :
    ∑ y, (initial x).p y * missed s y.1 = 2/9 := by
  rw [average (fun y => missed s y.1)]
  cases s <;> norm_num [Fin.sum_univ_three,pairAt,missed,rate,show (2:Dir) ≠ 0 by decide]

lemma simulation_error (s : Bool) (x : Pt) :
    TV (channel (!s) x) (Tables.post (channel s) (simulate s) x) = 1/9 := by
  calc
    _ = ∑ y, (initial x).p y * TV (report (!s) y x)
          (Tables.post (report s y) (repair s y.1) x) := by
      rw [tv_common,common_eq,Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      rw [tv_common,common_eq,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [joint,simulated,one_mul,one_mul,mul_max_of_nonneg _ _ ((initial x).nonneg y),
        mul_zero,mul_sub]
      rfl
    _ = _ := by
      simp only [local_error,← mul_div_assoc,← sum_div,missing_rate]
      norm_num

lemma error_upper (s : Bool) : Bayes.err (rule s) (rule (!s)) ≤ 1/9 := by
  let V := Tables.post (channel s) (simulate s)
  have hs : Supplies Set.univ (channel s) V := ⟨simulate s,fun _ _ _ => rfl⟩
  apply ((comparison (channel s) (channel (!s))).1.2
    (show peak (fun i => TV (channel (!s) i) (V i)) ∈ _ from ⟨V,hs,rfl⟩)).trans
  exact peak_le _ fun i => (simulation_error s i).le

end Info.Rank.Four
