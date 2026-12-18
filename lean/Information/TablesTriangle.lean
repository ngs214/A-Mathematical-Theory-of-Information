import Information.Profiles

noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Bayes

abbrev X := Fin 3

/-- A pair is indexed by its omitted element. 0,1,2 denote states 1,2,3. -/
def A : Exp X := ⟨X,fun x =>
  ⟨fun z => if z = x then 0 else 1/2,
    fun z => by dsimp; split <;> norm_num,
    by
      have e : ∀ z : X, (if z = x then (0:ℝ) else 1/2) =
          1/2 - if z = x then 1/2 else 0 := by intro z; split <;> norm_num
      simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
      norm_num [Fin.sum_univ_three]⟩⟩

def ans (x z : X) : Bool := decide (z = 1 ∧ x = 2)

def J : Exp X := ⟨X × Bool,fun x =>
  ⟨fun t => (A.W x).p t.1 * (Law.pure (ans x t.1)).p t.2,
    fun t => mul_nonneg ((A.W x).nonneg _) (Law.nonneg _ _),
    by rw [Fintype.sum_prod_type]; simp only [← mul_sum,Law.total,mul_one]⟩⟩

def G : MatrixTest X where
  U := Bool
  F x y := if x = 1 then 0 else if y = decide (x = 2) then 1/2 else 0
  nonneg := by intro x y; split_ifs <;> norm_num
  norm := by
    rw [N,Fin.sum_univ_three]
    apply le_trans (b := (1:ℝ)/2 + 0 + 1/2)
    · refine add_le_add (add_le_add (peak_le _ ?_) (peak_le _ ?_)) (peak_le _ ?_)
      all_goals intro y; cases y <;> split_ifs <;> norm_num <;> contradiction
    · norm_num

def H : MatrixTest X where
  U := Bool
  F x y := if y = decide (x = 1) then 1/3 else 0
  nonneg := by intro x y; split_ifs <;> norm_num
  norm := by
    rw [N,Fin.sum_univ_three]
    apply le_trans (b := (1:ℝ)/3 + 1/3 + 1/3)
    · refine add_le_add (add_le_add (peak_le _ ?_) (peak_le _ ?_)) (peak_le _ ?_)
      all_goals intro y; cases y <;> split_ifs <;> norm_num
    · norm_num

variable {U : Type} [Fintype U]

theorem binary (K : Channel X U) (F : X → Bool → ℝ) :
    value K F = ∑ u, max (∑ x, F x false * (K x).p u) (∑ x, F x true * (K x).p u) := by
  let v := fun u b => ∑ x, F x b * (K x).p u
  have he : ∀ d : U → Bool, dot F (groupOut K d) = ∑ u, v u (d u) := by
    intro d
    unfold groupOut
    rw [dot_map,dot,sum_comm]
  apply le_antisymm
  · apply peak_le
    intro d
    rw [he]
    refine sum_le_sum fun u _ => ?_
    cases d u
    · exact le_max_left _ _
    · exact le_max_right _ _
  · let d := fun u => decide (v u false ≤ v u true)
    apply le_trans _ (le_peak (fun d => dot F (groupOut K d)) d)
    rw [he]
    refine sum_le_sum fun u _ => ?_
    change max (v u false) (v u true) ≤ v u (d u)
    by_cases k : v u false ≤ v u true
    · simp [d,k,max_eq_right k]
    · simp [d,k,max_eq_left (le_of_not_ge k)]

theorem initial : eval A G = 3/4 ∧ eval A H = 2/3 := by
  change value A.W (G.F : X → Bool → ℝ) = _ ∧ value A.W (H.F : X → Bool → ℝ) = _
  unfold A G H
  rw [binary (U := X),binary (U := X),Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num [Fin.sum_univ_three,max_def,show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
    show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

theorem desired : increment A J G = 1/4 ∧ increment A J H = 0 := by
  unfold increment Profile.increment
  rw [initial.1,initial.2]
  change value J.W (G.F : X → Bool → ℝ) - _ = _ ∧ value J.W (H.F : X → Bool → ℝ) - _ = _
  unfold J A G H
  rw [binary (U := X × Bool),binary (U := X × Bool),Fintype.sum_prod_type,Fintype.sum_prod_type]
  norm_num [show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
    show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide,Law.pure,ans,Fintype.sum_prod_type,Fintype.sum_bool,
    Fin.sum_univ_three,max_def]

theorem max_TV (p q : Law U) : ∑ u, max (p.p u) (q.p u) = 1 + TV p q := by
  rw [tv_common,common,show (1:ℝ) + (1 - ∑ u, min (p.p u) (1 * q.p u)) =
    (∑ u, p.p u) + (∑ u, q.p u) - ∑ u, min (p.p u) (1 * q.p u) by rw [p.total,q.total]; ring]
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [one_mul,eq_sub_iff_add_eq,max_add_min]

theorem triangle_TV (p q r : Law U) : TV p r ≤ TV p q + TV q r := by
  rw [tv_common,tv_common,tv_common,common_eq,common_eq,common_eq,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  simp only [one_mul]
  apply max_le
  · linarith [le_max_left (p.p u - q.p u) 0,le_max_left (q.p u - r.p u) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem gains (D : Exp X) :
    4 * increment A (prod A D) G = TV (D.W 0) (D.W 2) ∧
    6 * increment A (prod A D) H = TV (D.W 0) (D.W 1) + TV (D.W 1) (D.W 2) := by
  unfold increment Profile.increment
  rw [initial.1,initial.2]
  change 4 * (value (prod A D).W (G.F : X → Bool → ℝ) - _) = _ ∧
    6 * (value (prod A D).W (H.F : X → Bool → ℝ) - _) = _
  unfold Bayes.prod A G H
  rw [binary (U := X × D.Y),binary (U := X × D.Y),Fintype.sum_prod_type,Fintype.sum_prod_type]
  norm_num [show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
    show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide,Law.prod,Fintype.sum_prod_type,Fin.sum_univ_three]


  have hn (i : X) (y : D.Y) := (D.W i).nonneg y
  have nn (i : X) (y : D.Y) : 0 ≤ 1/2 * (1/2 * (D.W i).p y) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hn i y))
  have nn' (y : D.Y) : 0 ≤ 1/3 * (1/2 * (D.W 0).p y) + 1/3 * (1/2 * (D.W 2).p y) :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hn 0 y)))
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hn 2 y)))
  simp only [fun i y => max_eq_right (nn i y),fun i y => max_eq_left (nn i y),
    fun y => max_eq_left (nn' y),← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ← mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/3),sum_add_distrib,
    ← mul_sum,Law.total,fun y => max_comm ((D.W 2).p y) ((D.W 1).p y),max_TV]
  constructor <;> ring

end Info.Triangle

