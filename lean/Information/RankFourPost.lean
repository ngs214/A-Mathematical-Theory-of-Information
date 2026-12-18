import Information.RankFourLower

/-! Conditional laws before and after the report, with every label retained. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {U : Type}

def priorQ (g : Pt → U) (y : Pair) (u : U) :=
  ∑ x, if g x = u then posterior prior.p initial y x else 0
def reportQ (s : Bool) (g : Pt → U) (y : Pair) (o : Option Bool) (u : U) :=
  ∑ x, if g x = u then posterior prior.p (channel s) (y,o) x else 0

lemma before_post (x : Pt) (y : Pair) : posterior prior.p initial y x = (drawn y).p x := by
  rw [posterior,← four_reverse]
  change _ / (reference prior initial).p y = _
  rw [pair_marginal,mul_div_cancel_left₀]
  norm_num [input]

lemma after_mass (s : Bool) (y : Pair) (o : Option Bool) :
    mass prior.p (channel s) (y,o) = ((answer s y.1 true).p o + (answer s y.1 false).p o) / 12 := by
  unfold mass
  rw [col_val]
  simp only [prior]
  ring

lemma after_none (s : Bool) (y : Pair) (h : rate s y.1 ≠ 1) (x : Pt) :
    posterior prior.p (channel s) (y,none) x = (drawn y).p x := by
  rw [posterior,after_mass,joint,← mul_assoc,← four_reverse]
  have hn : 1-rate s y.1 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [answer,if_true,input]
  have hd : 1 - rate s y.1 + (1 - rate s y.1) ≠ 0 := by intro he; apply hn; linarith
  field_simp
  ring

lemma after_some (s : Bool) (y : Pair) (h : rate s y.1 ≠ 0) (b : Bool) (x : Pt) :
    posterior prior.p (channel s) (y,some b) x = if endpoint y b = x then 1 else 0 := by
  rw [posterior,after_mass,joint,← mul_assoc,← four_reverse]
  have he : ((answer s y.1 true).p (some b) + (answer s y.1 false).p (some b)) = rate s y.1 := by
    cases b <;> simp (config := {decide := true}) [answer]
  rw [he]
  by_cases hx : x = endpoint y true
  · subst x
    rw [(encode _ _).2]
    cases b <;> simp (config := {decide := true}) [input,answer,drawn,pairs_distinct,
      Ne.symm (pairs_distinct y)]
    field_simp
    ring
  by_cases hk : x = endpoint y false
  · subst x
    rw [(encode _ _).2]
    cases b <;> simp (config := {decide := true}) [input,answer,drawn,pairs_distinct,
      Ne.symm (pairs_distinct y)]
    field_simp
    ring
  cases b <;> simp [drawn,hx,hk,Ne.symm hx,Ne.symm hk]

lemma before_bit (g : Pt → U) (y : Pair) (b : Bool) :
    priorQ g y (g (endpoint y b)) =
      if g (endpoint y true) = g (endpoint y false) then 1 else 1/2 := by
  have hh (x : Pt) : (drawn y).p x =
      (if x = endpoint y true then 1/2 else 0) + (if x = endpoint y false then 1/2 else 0) := by
    by_cases h : x = endpoint y true
    · simp [drawn,h,pairs_distinct]
    simp [drawn,h]
  simp only [priorQ,before_post,hh,ite_add_zero,sum_add_distrib]
  have h (z : Bool) : (∑ x, if g x = g (endpoint y b) then
      (if x = endpoint y z then (1:ℝ)/2 else 0) else 0) =
      if g (endpoint y z) = g (endpoint y b) then 1/2 else 0 := by
    rw [sum_eq_single (endpoint y z)]
    · simp
    · exact fun x _ hx => by simp [hx]
    · simp
  rw [h,h]
  cases b <;> by_cases e : g (endpoint y true) = g (endpoint y false) <;>
    norm_num [e,eq_comm]
  simp [Ne.symm e]

lemma post_disclose (s : Bool) (g : Pt → U) (y : Pair) (h : rate s y.1 ≠ 0) (b : Bool) :
    reportQ s g y (some b) (g (endpoint y b)) = 1 := by
  simp only [reportQ,after_some s y h]
  rw [sum_eq_single (endpoint y b)]
  · simp
  · exact fun _ _ hx => by simp [hx.symm]
  · simp

def changes (g : Pt → U) (y : Pair) := if g (endpoint y true) = g (endpoint y false) then
  (0:ℝ) else 1

def gain (s : Bool) (g : Pt → U) (x : Pt) (y : Pair) (o : Option Bool) :=
  logb 2 (reportQ s g y o (g x) / priorQ g y (g x))

lemma gain_live (s : Bool) (g : Pt → U) (x : Pt) (y : Pair) (o : Option Bool)
    (h : 0 < (channel s x).p (y,o)) :
    gain s g x y o = if o = none then 0 else changes g y := by
  rw [joint] at h
  have hp := pos_of_mul_pos_left h (Info.Law.nonneg _ _)
  have hh := pos_of_mul_pos_right h (Info.Law.nonneg _ _)
  have hx : fixed x y.1 = y.2 := by
    by_contra e
    simp [initial,e] at hp
  have hy : endpoint y (inside x y.1) = x := by
    have e := decode x y.1
    rwa [show pairAt x y.1 = y from Prod.ext rfl hx] at e
  cases o with
  | none =>
    have hn : rate s y.1 ≠ 1 := by intro e; simp [answer,e] at hh
    have he : reportQ s g y none = priorQ g y := by
      funext u
      simp only [reportQ,priorQ,after_none s y hn,before_post]
    rw [gain,he,if_pos rfl,div_self,logb_one]
    rw [← hy,before_bit]
    split <;> norm_num
  | some b =>
    have he : b = inside x y.1 := by
      by_contra e
      simp [answer,e,show some b ≠ none by simp] at hh
    have hn : rate s y.1 ≠ 0 := by intro e; simp [answer,e,he] at hh
    have hz : x = endpoint y b := by rw [he,hy]
    rw [gain,hz,post_disclose s g y hn,before_bit,if_neg (show some b ≠ none by simp),changes]
    split
    · simp
    norm_num

end Info.Rank.Four
