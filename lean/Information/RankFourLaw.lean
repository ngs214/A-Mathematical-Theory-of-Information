import Information.RankFourTable

/-! Joint laws of the ordered posterior lists; the insertion price retains
    the original matching between final and initial atoms. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology

def firstList : List ℝ := [1/2,1/2]
def finalList (o : Option Bool) : List ℝ := if o = none then firstList else [1]

lemma before_list (y : Pair) :
    (∀ b, posterior prior.p initial y (endpoint y b) = 1/2) ∧
    (∀ x, x ≠ endpoint y true → x ≠ endpoint y false → posterior prior.p initial y x = 0) := by
  simp only [before_post,drawn]
  constructor
  · intro b
    cases b <;> simp [Ne.symm (pairs_distinct y)]
  exact fun _ h k => by simp [h,k]

lemma final_list (s : Bool) (y : Pair) (o : Option Bool) (h : 0 < mass prior.p (channel s) (y,o)) :
    match o with
    | none => ∀ x, posterior prior.p (channel s) (y,none) x = posterior prior.p initial y x
    | some b => ∀ x, posterior prior.p (channel s) (y,some b) x =
        if endpoint y b = x then 1 else 0 := by
  rw [after_mass] at h
  cases o with
  | none =>
    have he : rate s y.1 ≠ 1 := by intro e; simp [answer,e] at h
    exact fun x => (after_none s y he x).trans (before_post x y).symm
  | some b =>
    have he : rate s y.1 ≠ 0 := by intro e; simp [answer,e] at h
    exact after_some s y he b

lemma pair_position_law (s : Bool) (f : Pair → Bool → Bool → ℝ) :
    expected s (fun x y o => f y (inside x y.1) o.isSome) =
      ∑ y, ∑ b, ((1-rate s y.1) * f y b false + rate s y.1 * f y b true) / 12 := by
  rw [branch_mean]
  simp only [(encode _ _).2,Option.isSome_none,Option.isSome_some]

lemma position_law (s : Bool) (f : Bool → Bool → ℝ) :
    expected s (fun x y o => f (inside x y.1) o.isSome) =
      ∑ b, (2/3 * f b false + 1/3 * f b true) / 2 := by
  rw [pair_position_law s (fun _ => f),sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  cases s <;> norm_num [Fin.sum_univ_three,Fintype.sum_bool,rate,
    show (2:Dir) ≠ 0 by decide] <;> ring

theorem list_law (s : Bool) (f : List ℝ → List ℝ → ℝ) :
    expected s (fun _ _ o => f firstList (finalList o)) =
      2/3 * f firstList firstList + 1/3 * f firstList [1] := by
  have h := position_law s (fun _ b => f firstList (if b then [1] else firstList))
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at h
  have he (o : Option Bool) : finalList o = if o.isSome then [1] else firstList := by
    cases o <;> simp [finalList]
  simp only [he]
  rw [h]
  ring

def price (s : Bool) (t : ℝ) (y : Pair) (o : Option Bool) :=
  ∑ x, min (posterior prior.p (channel s) (y,o) x) (t * posterior prior.p initial y x)

lemma price_branch (s : Bool) (t : ℝ) (ht : 0 ≤ t) (y : Pair) (o : Option Bool)
    (h : 0 < mass prior.p (channel s) (y,o)) :
    price s t y o = if o = none then min 1 t else min 1 (t/2) := by
  have hh := final_list s y o h
  cases o with
  | none =>
    change ∀ x, posterior prior.p (channel s) (y,none) x = posterior prior.p initial y x at hh
    have he (x : Pt) : min (posterior prior.p initial y x) (t * posterior prior.p initial y x) =
        min 1 t * posterior prior.p initial y x := by
      rw [min_mul_of_nonneg _ _ (show 0 ≤ posterior prior.p initial y x by
        rw [before_post]; exact (drawn y).nonneg _),one_mul]
    simp only [price,hh,he,if_true,← mul_sum]
    simp only [before_post,Info.Law.total,mul_one]
  | some b =>
    change ∀ x, posterior prior.p (channel s) (y,some b) x = _ at hh
    rw [price,if_neg (show some b ≠ none by simp),sum_eq_single (endpoint y b)]
    · rw [hh,(before_list y).1 b,if_pos rfl]
      ring_nf
    · intro x _ hx
      rw [hh,if_neg hx.symm,before_post,min_eq_left (mul_nonneg ht ((drawn y).nonneg _))]
    · simp

theorem price_mean (s : Bool) {t : ℝ} (ht : 0 ≤ t) :
    expected s (fun _ y o => price s t y o) =
      2/3 * min 1 t + 1/3 * min 1 (t/2) := by
  let f : List ℝ → List ℝ → ℝ := fun _ v => if v.length = 2 then min 1 t else min 1 (t/2)
  have he := list_law s f
  simp only [f,firstList,List.length_cons,List.length_nil,Nat.reduceAdd,if_true,
    show (1:ℕ) ≠ 2 by decide,if_false] at he
  apply Eq.trans _ he
  refine sum_congr rfl fun x _ => congrArg (prior.p x * ·)
    (sum_congr rfl fun y _ => sum_congr rfl fun o _ => ?_)
  rcases ((channel s x).nonneg (y,o)).eq_or_lt with h|h
  · simp [← h]
  have hp := (mul_pos (show 0 < prior.p x by norm_num [prior]) h).trans_le
    (mass_ge prior.nonneg (channel s) _ _)
  dsimp only
  rw [price_branch s t ht y o hp]
  cases o <;> simp [finalList,firstList]

end Info.Rank.Four
