import Information.ScoreWindow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
noncomputable section
open MeasureTheory Filter Topology
namespace Info.Scale.Score
def squareMeasure := (volume : Measure ℝ).prod (volume : Measure ℝ)
def pass (j : Bool) (x : ℝ) := Set.Ioc 0 x ×ˢ Set.Ioc 0 (if j then x else 1)
def funOf (j : Bool) (x : ℝ) := if j then x^2 else x

theorem pass_iff (j : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (u : ℝ × ℝ) :
    u ∈ pass j x ↔ u ∈ pass false 1 ∧ (if j then max u.1 u.2 else u.1) ≤ x := by
  cases j <;> simp only [pass,Set.mem_prod,Set.mem_Ioc,if_true,Bool.false_eq_true,if_false,max_le_iff]
  · exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans hx.2⟩,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans hx.2⟩,⟨h.2.1,h.2.2.trans hx.2⟩⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1.1,h.2.1⟩,h.1.2.1,h.2.2⟩⟩

theorem uniform_thresholds (j : Bool) {x : ℝ} (hx : 0 ≤ x) :
    squareMeasure.real (pass j x) = funOf j x := by
  rw [squareMeasure,pass,measureReal_prod_prod,Real.volume_real_Ioc,Real.volume_real_Ioc]
  cases j <;> simp [funOf,hx,sq]

theorem threshold_interval (j : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    squareMeasure.real (pass j y \ pass j x) = funOf j y - funOf j x := by
  have he : pass j x ⊆ pass j y := by
    cases j <;> exact Set.prod_mono (Set.Ioc_subset_Ioc_right hy)
      (Set.Ioc_subset_Ioc_right (by simp [hy]))
  have hf (t : ℝ) : squareMeasure (pass j t) ≠ ⊤ := by
    simp only [squareMeasure,pass,Measure.prod_prod,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [Measure.real_def,measure_diff he (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
    (hf x),ENNReal.toReal_sub_of_le (measure_mono he) (hf _),← Measure.real_def,← Measure.real_def,
    uniform_thresholds _ (hx.trans hy),uniform_thresholds _ hx]

theorem level_conditional (j : Bool) {n i : ℕ} (hn : 0 < n) (hi : i < n^2) :
    pass j (z n (i+1)) ⊆ pass j (endZ n) ∧
    0 < squareMeasure.real (pass j (endZ n)) ∧
    squareMeasure.real (pass j (z n (i+1)) \ pass j (z n i)) /
      squareMeasure.real (pass j (endZ n)) = weight (funOf j) n i / funOf j (endZ n) := by
  have hm := (z_mono hn).monotone (show i+1 ≤ n^2 from hi)
  have he : 0 < endZ n := z_pos _ _ (by positivity)
  refine ⟨Set.prod_mono (Set.Ioc_subset_Ioc_right hm) (Set.Ioc_subset_Ioc_right (by
    cases j <;> simp [endZ,hm])),?_⟩
  rw [threshold_interval j (z_unit _ _).1 ((z_mono hn) (Nat.lt_succ_self _)).le,
    uniform_thresholds _ he.le]
  exact ⟨by cases j <;> simp [funOf,he],rfl⟩

def trial (A : Chan) (n : ℕ) (j : Bool) :=
  mean A (fun k => squareMeasure.real (pass j (X n k)))

def binaryDistance (x m : ℝ) := (x-m)^2 + ((1-x)-(1-m))^2
theorem threshold_covariance (A : Chan) (n : ℕ) :
    trial A n false = m1 A n ∧ trial A n true = m2 A n ∧
    trial A n true - trial A n false ^ 2 = mse A n (m1 A n) ∧
    mse A n (m1 A n) = (1/2:ℝ)*mean A (fun i => binaryDistance (X n i) (m1 A n)) := by
  have hu (j : Bool) (i : ℕ) : squareMeasure.real (pass j (X n i)) = funOf j (X n i) :=
    uniform_thresholds _ (z_unit _ _).1
  simp only [trial,hu,funOf,if_true,Bool.false_eq_true,if_false]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [mse_eq]
    unfold m1 m2
    ring
  have hh := (mse_sum A n (m1 A n)).mul_left 2
  have he : mean A (fun i => binaryDistance (X n i) (m1 A n)) =
      2*(m2 A n-2*m1 A n*m1 A n+m1 A n^2) :=
    (hh.congr_fun (g:=fun i => binaryDistance (X n i) (m1 A n)*mass A i)
      (fun i => by unfold binaryDistance;ring)).tsum_eq
  rw [he,mse_eq];ring
theorem posterior (A : Chan) (n : ℕ) (x : ℝ)
    (hx : 0 < prob A {i | X n i = x}) :
    mean A (fun i => if X n i = x then squareMeasure.real (pass false (X n i)) else 0) /
      prob A {i | X n i = x} = x := by
  rw [div_eq_iff hx.ne']
  apply HasSum.tsum_eq
  apply ((has_prob A {i | X n i = x}).mul_left x).congr_fun
  intro i
  have he : squareMeasure.real (pass false (X n i)) = X n i :=
    uniform_thresholds false (z_unit n _).1
  simp only [he]
  by_cases hi : X n i = x <;> simp [hi]
end Info.Scale.Score
