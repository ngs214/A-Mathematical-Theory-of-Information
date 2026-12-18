import Information.AggInsert
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone
noncomputable section
open Filter Topology Real
open scoped Classical
namespace Info.Agg

/-- Integral against the finite atomic measure with mass time at each odds. -/
def moment (A : Jobs) (f : ℝ → ℝ) := (A.map fun x => x.time * f (odds x)).sum
def atomMass (A : Jobs) (u : ℝ) := moment A (fun v => if u = v then 1 else 0)
def slopeL (A : Jobs) (u : ℝ) := moment A (fun v => if u ≤ v then 1 else 0)
def slopeR (A : Jobs) (u : ℝ) := moment A (fun v => if u < v then 1 else 0)

theorem price_odds (s : ℝ) (x : Job) : price s x = x.time * min (odds x) s := by
  rw [price,mul_min_of_nonneg _ _ x.pos.le,odds,mul_div_cancel₀ _ x.pos.ne',mul_comm s]

theorem curve_integral (A : Jobs) (s : ℝ) : curve A s = moment A (fun u => min u s) := by
  simp only [curve,moment,show price s = _ from funext (price_odds s)]

theorem moment_add (A B : Jobs) (f : ℝ → ℝ) : moment (A++B) f = moment A f + moment B f := by
  simp [moment]

theorem curve_cons (x : Job) (A : Jobs) (s : ℝ) :
    curve (x :: A) s = price s x + curve A s := by simp [curve]

theorem left_price (x : Job) (u : ℝ) :
    HasDerivWithinAt (fun s => price s x) (x.time * if u ≤ odds x then 1 else 0)
      (Set.Iio u) u := by
  by_cases h : u ≤ odds x
  · rw [if_pos h]
    apply ((hasDerivAt_id' u).const_mul x.time).hasDerivWithinAt.congr
    · intro s hs
      rw [price_odds,min_eq_right ((le_of_lt hs).trans h)]
    rw [price_odds,min_eq_right h]
  · rw [if_neg h,mul_zero]
    apply (hasDerivAt_const u (x.time * odds x)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge h))] with s hs
      rw [price_odds,min_eq_left (le_of_lt hs)]
    rw [price_odds,min_eq_left (le_of_not_ge h)]

theorem right_price (x : Job) (u : ℝ) :
    HasDerivWithinAt (fun s => price s x) (x.time * if u < odds x then 1 else 0)
      (Set.Ioi u) u := by
  by_cases h : u < odds x
  · rw [if_pos h]
    apply ((hasDerivAt_id' u).const_mul x.time).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
      rw [price_odds,min_eq_right (le_of_lt hs)]
    rw [price_odds,min_eq_right h.le]
  · rw [if_neg h,mul_zero]
    apply (hasDerivAt_const u (x.time * odds x)).hasDerivWithinAt.congr
    · intro s hs
      rw [price_odds,min_eq_left ((le_of_not_gt h).trans (le_of_lt hs))]
    rw [price_odds,min_eq_left (le_of_not_gt h)]

theorem slopes (A : Jobs) (u : ℝ) :
    HasDerivWithinAt (curve A) (slopeL A u) (Set.Iio u) u ∧
    HasDerivWithinAt (curve A) (slopeR A u) (Set.Ioi u) u := by
  induction A with
  | nil => exact ⟨(hasDerivAt_const _ _).hasDerivWithinAt,(hasDerivAt_const _ _).hasDerivWithinAt⟩
  | cons x A ih => exact ⟨(left_price x u).add ih.1,(right_price x u).add ih.2⟩

theorem jump (A : Jobs) (u : ℝ) :
    atomMass A u = derivWithin (curve A) (Set.Iio u) u -
      derivWithin (curve A) (Set.Ioi u) u := by
  rw [(slopes A u).1.derivWithin (uniqueDiffWithinAt_Iio _),
    (slopes A u).2.derivWithin (uniqueDiffWithinAt_Ioi _)]
  induction A with
  | nil => simp [atomMass,slopeL,slopeR,moment]
  | cons x A ih =>
    simp only [atomMass,slopeL,slopeR,moment,List.map_cons,List.sum_cons] at *
    rw [ih]
    rcases lt_trichotomy u (odds x) with h|h|h
    · rw [if_neg h.ne,if_pos h.le,if_pos h]; ring
    · rw [if_pos h,if_pos h.le,if_neg (not_lt_of_ge h.ge)]; ring
    · rw [if_neg h.ne',if_neg (not_le_of_gt h),if_neg (not_lt_of_ge h.le)]; ring

theorem lost_at_zero (A : Jobs) :
    atomMass A 0 = (A.map Job.time).sum - derivWithin (curve A) (Set.Ioi 0) 0 := by
  rw [jump,(slopes A 0).1.derivWithin (uniqueDiffWithinAt_Iio _)]
  have h : ∀ x, 0 ≤ odds x := fun x => div_nonneg x.nonneg x.pos.le
  simp [slopeL,moment,h]

end Info.Agg
