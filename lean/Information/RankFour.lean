import Information.RankTwo

/-! The four-point example, represented by two binary coordinates.
    A pair is a matching direction together with one fixed bit. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology

abbrev Pt := Bool × Bool
abbrev Dir := Fin 3
abbrev Pair := Dir × Bool
abbrev Report := Pair × Option Bool

def fixed (x : Pt) (d : Dir) := if d = 0 then x.1 else if d = 1 then x.2 else xor x.1 x.2
def inside (x : Pt) (d : Dir) := if d = 0 then x.2 else x.1
def endpoint (y : Pair) (b : Bool) : Pt :=
  if y.1 = 0 then (y.2,b) else if y.1 = 1 then (b,y.2) else (b,xor y.2 b)
def pairAt (x : Pt) (d : Dir) : Pair := (d,fixed x d)

lemma decode : ∀ x d, endpoint (pairAt x d) (inside x d) = x := by decide
lemma encode : ∀ y b, pairAt (endpoint y b) y.1 = y ∧ inside (endpoint y b) y.1 = b := by decide
lemma pairs_distinct : ∀ y, endpoint y true ≠ endpoint y false := by decide
def hasPair (x z : Pt) (y : Pair) :=
  (x = endpoint y true ∧ z = endpoint y false) ∨ (x = endpoint y false ∧ z = endpoint y true)
lemma enumerate : ∀ x z : Pt, x ≠ z → ∃! y : Pair,
    hasPair x z y := by
  unfold ExistsUnique hasPair
  decide

def input : Info.Law Pair := ⟨fun _ => 1/6,fun _ => by norm_num,by norm_num⟩
def prior : Info.Law Pt := ⟨fun _ => 1/4,fun _ => by norm_num,by norm_num⟩

def initial : Channel Pt Pair := fun x =>
  ⟨fun y => if fixed x y.1 = y.2 then 1/3 else 0,
   fun y => by dsimp; split <;> norm_num,
   by rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_three]⟩

def drawn : Channel Pair Pt := fun y =>
  ⟨fun x => if x = endpoint y true then 1/2 else if x = endpoint y false then 1/2 else 0,
   fun x => by dsimp; split_ifs <;> norm_num,
   by
     have eq (x : Pt) : (if x = endpoint y true then (1:ℝ)/2 else
         if x = endpoint y false then 1/2 else 0) =
         (if x = endpoint y true then 1/2 else 0) + (if x = endpoint y false then 1/2 else 0) := by
       by_cases h : x = endpoint y true
       · simp [h,pairs_distinct]
       simp [h]
     simp only [eq,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
     norm_num⟩

lemma initial_iff (x : Pt) (y : Pair) :
    fixed x y.1 = y.2 ↔ x = endpoint y true ∨ x = endpoint y false := by
  constructor
  · intro h
    have hh := decode x y.1
    rw [show pairAt x y.1 = y from Prod.ext rfl h] at hh
    cases he : inside x y.1 <;> rw [he] at hh <;> simp [← hh]
  · rintro (rfl|rfl)
    · exact congrArg Prod.snd (encode y true).1
    · exact congrArg Prod.snd (encode y false).1

lemma four_reverse (x : Pt) (y : Pair) :
    input.p y * (drawn y).p x = prior.p x * (initial x).p y := by
  simp only [input,drawn,prior,initial,initial_iff]
  split_ifs <;> norm_num <;> tauto

lemma pair_marginal (y : Pair) : (reference prior initial).p y = input.p y := by
  simp only [reference,mass,← four_reverse,← mul_sum,Info.Law.total,mul_one]

def rate (same : Bool) (d : Dir) : ℝ := if same then (if d = 0 then 1 else 0) else 1/3
lemma rate_nn (s : Bool) (d : Dir) : 0 ≤ rate s d ∧ rate s d ≤ 1 := by
  unfold rate
  split_ifs <;> norm_num

def answer (s : Bool) (d : Dir) (b : Bool) : Info.Law (Option Bool) :=
  ⟨fun o => if o = none then 1-rate s d else if o = some b then rate s d else 0,
   fun o => by dsimp; split; exact sub_nonneg.mpr (rate_nn _ _).2; split; exact (rate_nn _ _).1; exact le_rfl,
   by rw [Fintype.sum_option];simp⟩
def report (s : Bool) (y : Pair) : Channel Pt (Option Bool) :=
  fun x => answer s y.1 (inside x y.1)
def channel (s : Bool) : Channel Pt Report := jointBy initial (report s)
def rule (s : Bool) : Exp Pt := ⟨Report,channel s⟩

lemma joint (s : Bool) (x : Pt) (y : Pair) (o : Option Bool) :
    (channel s x).p (y,o) = (initial x).p y * (answer s y.1 (inside x y.1)).p o := rfl

lemma average (g : Pair → ℝ) (x : Pt) :
    ∑ y, (initial x).p y * g y = ∑ d, (1/3:ℝ) * g (pairAt x d) := by
  rw [Fintype.sum_prod_type]
  simp [initial,ite_mul,pairAt]

lemma rate_sum (s : Bool) : ∑ d : Dir, rate s d = 1 := by
  cases s <;> norm_num [Fin.sum_univ_three,rate,show (2:Dir) ≠ 0 by decide]

lemma disclosure_chance (s : Bool) (x : Pt) :
    ∑ y, ∑ b, (channel s x).p (y,some b) = 1/3 := by
  simp only [joint,← mul_sum]
  rw [average]
  simp [answer,pairAt,← mul_sum,rate_sum]

end Info.Rank.Four
