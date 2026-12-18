import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Filter Topology Real
namespace Info.Agg

abbrev W := {x : ℝ // 0 < x}
def unit : W := ⟨1, one_pos⟩
def two : W := ⟨2, by norm_num⟩
def times (x y : W) : W := ⟨x.val * y.val, mul_pos x.property y.property⟩
def ratio (x y : W) : W := ⟨x.val / y.val, div_pos x.property y.property⟩
def bits (x : ℝ) : W := ⟨2 ^ x, rpow_pos_of_pos (by norm_num) x⟩

@[simp] theorem times_unit (x : W) : times x unit = x := by
  ext
  simp [times, unit]

@[simp] theorem unit_times (x : W) : times unit x = x := by
  ext
  simp [times, unit]

theorem times_comm (x y : W) : times x y = times y x := by
  ext
  exact mul_comm _ _

@[simp] theorem bits_zero : bits 0 = unit := by
  ext
  simp [bits, unit]

@[simp] theorem bits_one : bits 1 = two := by
  ext
  simp [bits, two]

@[simp] theorem bits_log (x : W) : bits (logb 2 x.val) = x := by
  ext
  exact rpow_logb (by norm_num) (by norm_num) x.property

@[simp] theorem log_bits (x : ℝ) : logb 2 (bits x).val = x :=
  logb_rpow (by norm_num) (by norm_num)

theorem bits_add (x y : ℝ) : bits (x+y) = times (bits x) (bits y) := by
  ext
  exact rpow_add (by norm_num) _ _

/-- Local boundedness on positive arguments in a neighborhood of one. -/
def Near (g : W → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 1, ∀ ht : 0 < t, g ⟨t,ht⟩ ≤ M

theorem logHomo {g : W → ℝ} (add : ∀ x y, g (times x y) = g x + g y)
    (bnd : Near g) (x : W) : g x = g two * logb 2 x.val := by
  let f : ℝ →+ ℝ := {
    toFun := fun t => g (bits t)
    map_zero' := by
      rw [bits_zero]
      have h := add unit unit
      rw [times_unit] at h
      linarith
    map_add' := fun a b => by rw [bits_add, add] }
  have hc : Continuous f := by
    obtain ⟨M,hm⟩ := bnd
    have ht : Tendsto (fun t : ℝ => (bits t).val) (𝓝 0) (𝓝 1) := by
      have h : Continuous (fun t : ℝ => (2:ℝ)^t) :=
        Real.continuous_const_rpow (by norm_num)
      simpa [bits,ContinuousAt] using h.continuousAt (x := 0)
    have he : ∀ᶠ t in 𝓝 0, f t ≤ M :=
      (ht.eventually hm).mono fun t h => h (bits t).property
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using continuous_neg.continuousAt (x := (0:ℝ))
    refine f.continuous_of_isBounded_nhds_zero (he.and (hn.eventually he)) ?_
    apply Bornology.IsBounded.subset (Metric.isBounded_Icc (a := -M) (b := M))
    rintro _ ⟨t,⟨h1,h2⟩,rfl⟩
    change f (-t) ≤ M at h2
    rw [map_neg] at h2
    exact ⟨by linarith,h1⟩
  have h := map_real_smul f hc (logb 2 x.val) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  change g (bits (logb 2 x.val)) = _ * g (bits 1) at h
  rw [bits_log,bits_one,mul_comm] at h
  exact h


/-- Nonempty lists are the domain of scores. The value on [] is unused. -/
abbrev Pair := W × W
def diag (s : W) : Pair := (s,s)
def plus (x y : W) : W := ⟨x.val + y.val, add_pos x.property y.property⟩
def combine (x y : Pair) : Pair := (plus x.1 y.1, plus x.2 y.2)
def prod (x y : Pair) : Pair := (times x.1 y.1, times x.2 y.2)
def sameRay (x y : Pair) := x.1.val * y.2.val = y.1.val * x.2.val

structure Admissible (J : List Pair → ℝ) : Prop where
  positive : ∀ A, A ≠ [] → 0 < J A
  splitting : ∀ x y, sameRay x y → J [x,y] = J [combine x y]
  subst : ∀ A B C D, A ≠ [] → B ≠ [] → C ≠ [] → D ≠ [] →
    J A = J C → J B = J D → J (A++B) = J (C++D)
  calibrated : ∀ x, J [diag x] = x.val
  units : ∀ x y z, J [x] = J [y] → J [prod z x] = J [prod z y]
  bdd : Near (fun x => J [(x,unit)])

def term (p : ℝ) (x : Pair) := x.1.val ^ p * x.2.val ^ (1-p)
def Z (p : ℝ) (A : List Pair) : ℝ := (A.map (term p)).sum

theorem term_ratio (p : ℝ) (x : Pair) :
    term p x = x.2.val * (x.1.val/x.2.val)^p := by
  unfold term
  rw [div_rpow x.1.property.le x.2.property.le,rpow_sub x.2.property, rpow_one]
  ring

theorem term_prod (p : ℝ) (x y : Pair) : term p (prod x y) = term p x * term p y := by
  simp only [term,prod,times, mul_rpow x.1.property.le y.1.property.le,
    mul_rpow x.2.property.le y.2.property.le]
  ring

theorem term_split (p : ℝ) (x y : Pair) (h : sameRay x y) :
    term p (combine x y) = term p x + term p y := by
  rw [term_ratio,term_ratio,term_ratio]
  have h1 : x.1.val/x.2.val = y.1.val/y.2.val :=
    (div_eq_div_iff x.2.property.ne' y.2.property.ne').mpr h
  have h2 : (combine x y).1.val/(combine x y).2.val = y.1.val/y.2.val := by
    apply (div_eq_div_iff (combine x y).2.property.ne' y.2.property.ne').mpr
    change (x.1.val+y.1.val)*y.2.val = y.1.val*(x.2.val+y.2.val)
    unfold sameRay at h
    rw [add_mul,h,mul_add]
  rw [h1,h2]
  exact add_mul _ _ _

@[simp] theorem Z_nil (p : ℝ) : Z p [] = 0 := rfl
@[simp] theorem Z_single (p : ℝ) (x : Pair) : Z p [x] = term p x := by simp [Z]
@[simp] theorem Z_append (p : ℝ) (A B : List Pair) :
    Z p (A++B) = Z p A + Z p B := by simp [Z]
@[simp] theorem Z_cons (p : ℝ) (x : Pair) (A : List Pair) :
    Z p (x::A) = term p x + Z p A := by simp [Z]

theorem Z_pos (p : ℝ) {A : List Pair} (ha : A ≠ []) : 0 < Z p A := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    have h : 0 < term p x := mul_pos (rpow_pos_of_pos x.1.property _)
      (rpow_pos_of_pos x.2.property _)
    by_cases hA : A = []
    · simpa [hA] using h
    rw [Z_cons]
    exact add_pos h (ih hA)

theorem Z_admissible (p : ℝ) : Admissible (Z p) where
  positive := fun _ ha => Z_pos p ha
  splitting := by
    intro x y h
    rw [Z_cons,Z_single,Z_single,term_split _ _ _ h]
  subst := by
    intro A B C D _ _ _ _ h k
    rw [Z_append,Z_append,h,k]
  calibrated := by
    intro x
    rw [Z_single,term_ratio]
    simp [diag, div_self x.property.ne']
  units := by
    intro x y z h
    rw [Z_single,Z_single] at h
    rw [Z_single,Z_single,term_prod,term_prod,h]
  bdd := by
    refine ⟨2, ?_⟩
    have ht : Tendsto (fun x : ℝ => x^p) (𝓝 1) (𝓝 1) := by
      simpa [ContinuousAt] using (continuousAt_id (x := (1:ℝ))).rpow_const
        (p := p) (Or.inl (by simp))
    filter_upwards [ht.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with t hlt ht'
    rw [Z_single,term_ratio]
    simp only [unit,div_one,one_mul]
    exact hlt.le

variable {J : List Pair → ℝ}

def represent (h : Admissible J) (A : List Pair) (ha : A ≠ []) : W :=
  ⟨J A,h.positive A ha⟩

theorem Admissible.repr (h : Admissible J) (A : List Pair) (ha : A ≠ []) :
    J A = J [diag (represent h A ha)] := (h.calibrated (represent h A ha)).symm

theorem Admissible.add (h : Admissible J) {A B} (ha : A ≠ []) (hb : B ≠ []) :
    J (A++B) = J A + J B := by
  let x := represent h A ha
  let y := represent h B hb
  rw [h.subst A B _ _ ha hb (by simp) (by simp) (h.repr A ha) (h.repr B hb)]
  change J [diag x,diag y] = _
  rw [h.splitting _ _ (show sameRay (diag x) (diag y) from mul_comm _ _)]
  exact h.calibrated (plus x y)

theorem prod_comm (x y : Pair) : prod x y = prod y x := by
  simp only [prod,times_comm x.1 y.1,times_comm x.2 y.2]

theorem Admissible.mul (h : Admissible J) (x y) :
    J [prod x y] = J [x] * J [y] := by
  let a := represent h [x] (by simp)
  let b := represent h [y] (by simp)
  rw [prod_comm, h.units _ _ y (h.repr [x] (by simp)),prod_comm,
    h.units _ _ (diag a) (h.repr [y] (by simp))]
  exact h.calibrated (times a b)

def order (J : List Pair → ℝ) := logb 2 (J [(two,unit)])

theorem Admissible.power (h : Admissible J) (x : W) :
    J [(x,unit)] = x.val ^ order J := by
  let g : W → ℝ := fun t => logb 2 (J [(t,unit)])
  have hadd : ∀ x y, g (times x y) = g x + g y := by
    intro a b
    have hh := h.mul (a,unit) (b,unit)
    simp only [prod,times_unit] at hh
    simp only [g,hh,logb_mul (h.positive [(a,unit)] (by simp)).ne'
      (h.positive [(b,unit)] (by simp)).ne']
  have hb : Near g := by
    obtain ⟨M,hM⟩ := h.bdd
    refine ⟨logb 2 M, ?_⟩
    filter_upwards [hM] with t ht ht'
    exact logb_le_logb_of_le (by norm_num) (h.positive _ (by simp)) (ht ht')
  have hlog := logHomo hadd hb x
  have hp := h.positive [(x,unit)] (by simp)
  calc
    _ = (2:ℝ) ^ g x := (rpow_logb (by norm_num) (by norm_num) hp).symm
    _ = _ := by
      rw [hlog,mul_comm,rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        rpow_logb (by norm_num) (by norm_num) x.property]
      rfl

theorem Admissible.single (h : Admissible J) (x : Pair) : J [x] = term (order J) x := by
  have hr : prod (diag x.2) (ratio x.1 x.2, unit) = x := by
    ext
    · simp [prod,diag,times,ratio,mul_div_cancel₀ _ x.2.property.ne']
    · simp [prod,diag]
  calc
    J [x] = J [prod (diag x.2) (ratio x.1 x.2, unit)] := by rw [hr]
    _ = _ := by rw [h.mul,h.calibrated,h.power,term_ratio]; rfl

theorem Admissible.sum (h : Admissible J) {A} (ha : A ≠ []) : J A = Z (order J) A := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    by_cases hA : A = []
    · rw [hA,Z_single,h.single]
    change J ([x] ++ A) = _
    rw [h.add (by simp) hA,h.single,ih hA,Z_cons]

theorem Z_exchange (p : ℝ) (A : List Pair) :
    Z p A = Z (1-p) (A.map Prod.swap) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.map_cons,Z_cons,Z_cons,ih]
    simp only [term,Prod.fst_swap,Prod.snd_swap,sub_sub_cancel]
    rw [mul_comm]

theorem Z_order (p : ℝ) : order (Z p) = p := by
  simp [order,term,two,unit,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)]

theorem twoCosts : Admissible J ↔ ∃! p : ℝ, ∀ A, A ≠ [] → J A = Z p A := by
  constructor
  · intro h
    refine ⟨order J,fun _ ha => h.sum ha, ?_⟩
    intro p hp
    conv_lhs => rw [← Z_order p]
    unfold order
    rw [hp _ (by simp)]
  · rintro ⟨p,hp,-⟩
    have h := Z_admissible p
    constructor
    · intro A ha
      rw [hp _ ha]
      exact Z_pos p ha
    · intro x y he
      rw [hp _ (by simp),hp _ (by simp),h.splitting _ _ he]
    · intro A B C D ha hb hc hd h1 h2
      rw [hp _ ha,hp _ hc] at h1
      rw [hp _ hb,hp _ hd] at h2
      rw [hp _ (by simp [ha]),hp _ (by simp [hc]),Z_append,Z_append,h1,h2]
    · intro x
      rw [hp _ (by simp),h.calibrated]
    · intro x y z he
      rw [hp _ (by simp),hp _ (by simp)] at he
      rw [hp _ (by simp),hp _ (by simp),h.units _ _ _ he]
    · obtain ⟨M,hM⟩ := h.bdd
      refine ⟨M, ?_⟩
      filter_upwards [hM] with t ht ht'
      rw [hp _ (by simp)]
      exact ht ht'


/-- Auxiliary tensor product uses exactly the left-then-right enumeration of pairs. -/
def tensor (A B : List Pair) := A.flatMap (fun x => B.map (prod x))

theorem Z_change (p : ℝ) (x : Pair) (B : List Pair) :
    Z p (B.map (prod x)) = term p x * Z p B := by
  simp only [Z,List.map_map,Function.comp_def,term_prod]
  exact List.sum_map_mul_left _ _ _

theorem Z_tensor (p : ℝ) (A B : List Pair) :
    Z p (tensor A B) = Z p A * Z p B := by
  induction A with
  | nil => simp [tensor]
  | cons x A ih =>
    simp only [tensor,List.flatMap_cons,Z_append,Z_change,Z_cons,add_mul] at *
    rw [ih]

theorem Z_symmetry (p : ℝ) :
    (∀ A : List Pair, A ≠ [] → Z p A = Z p (A.map Prod.swap)) ↔ p = 1/2 := by
  constructor
  · intro h
    have he : Z p [(two,unit)] = Z (1-p) [(two,unit)] := by
      rw [h _ (by simp),Z_exchange p]
      rfl
    have he' : order (Z p) = order (Z (1-p)) := congrArg (logb 2) he
    rw [Z_order,Z_order] at he'
    linarith
  · rintro rfl A _
    simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num] using Z_exchange (1/2) A

end Info.Agg
