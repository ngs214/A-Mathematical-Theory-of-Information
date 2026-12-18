import Information.RankMeans

/-! Finite deadline tests, exchange, and decomposition of an actual
    paired saving as the sum of all weighted changes of list success. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Ω X Y Z : Type} [Fintype I] [Fintype Ω] {N : ℕ}

def hit (j k : ℕ) : ℝ := if j < k then 1 else 0
def tick (n : ℕ) := logb 2 (1 + 1 / ((n:ℝ)+1))

lemma tick_nonneg (n : ℕ) : 0 ≤ tick n := logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity))

lemma tick_sub (n : ℕ) :
    tick n = logb 2 (((n+1:ℕ):ℝ)+1) - logb 2 ((n:ℝ)+1) := by
  rw [← logb_div (by positivity) (by positivity)]
  unfold tick
  congr 1
  rw [Nat.cast_add,Nat.cast_one,add_div,div_self (by positivity : (n:ℝ)+1 ≠ 0)]

lemma rank_integral (j m : ℕ) (hj : j ≤ m) :
    (∑ n ∈ range m, tick n * (1-hit j (n+1))) = logb 2 ((j:ℝ)+1) := by
  have hh (n : ℕ) : tick n * (1-hit j (n+1)) = if n < j then tick n else 0 := by
    unfold hit
    split_ifs <;> first | omega | ring
  simp_rw [hh]
  rw [← sum_filter,show (range m).filter (fun n => n < j) = range j by
    ext n; simp only [mem_filter,mem_range]; omega]
  simp_rw [tick_sub]
  rw [sum_range_sub (fun n => logb 2 ((n:ℝ)+1))]
  simp

lemma exchange_deadline (p : Law I) (e : I ≃ Fin (Fintype.card I)) (a b : I)
    (he : e a < e b) (hp : p a < p b) (k : ℕ) :
    let change := p.mean (fun i => hit (e (Equiv.swap a b i)).val k) -
                    p.mean (fun i => hit (e i).val k)
    (e a).val < k ∧ k ≤ (e b).val → 0 < change := by
  intro change h
  have hab : a ≠ b := fun eq => he.ne (congrArg e eq)
  unfold change
  rw [Law.mean,Law.mean,← sum_sub_distrib,← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hab,mem_univ b⟩)]
  rw [sum_eq_zero (fun i hi => by
    have h1 := (mem_erase.mp hi).1
    have h2 := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1,sub_self])]
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,hit,if_pos h.1,
    if_neg (not_lt.mpr h.2),mul_zero,mul_one,sub_zero,add_zero,zero_sub]
  linarith

lemma unchanged_deadline (p : Law I) (e : I ≃ Fin (Fintype.card I)) (a b : I)
    (he : e a < e b) (k : ℕ) (h : k ≤ (e a).val ∨ (e b).val < k) :
    p.mean (fun i => hit (e (Equiv.swap a b i)).val k) = p.mean (fun i => hit (e i).val k) := by
  have hh : hit (e a).val k = hit (e b).val k := by
    have h' : (e a).val < (e b).val := he
    unfold hit
    split_ifs <;> first | omega | rfl
  apply congrArg p.mean
  funext i
  by_cases hia : i = a
  · simp [hia,hh]
  by_cases hib : i = b
  · simp [hib,hh]
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]

variable {p : Law Ω} {x : Ω → X} {w : Ω → Y} {v : Ω → Z}

def place (s : Orders p x w N) (a : Ω × Fin N) :=
  let y := tag x w a.1
  ((s y.1).ord (y.2,a.2)).val

def test (s : Orders p x w N) (k : ℕ) (a : Ω × Fin N) := hit (place s a) k

lemma place_le (s : Orders p x w N) (a : Ω × Fin N) :
    place s a ≤ N * Fintype.card (Values x) - 1 := by
  let y := tag x w a.1
  have h : place s a < Fintype.card (Row x w y.1 × Fin N) := Fin.isLt _
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm] at h
  exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h (Nat.mul_le_mul_left N (row_size x w _)))

theorem decompose (s : Orders p x w N) (t : Orders p x v N) (a : Ω × Fin N) :
    saving s t a = ∑ n ∈ range (N * Fintype.card (Values x) - 1),
      tick n * (test t (n+1) a - test s (n+1) a) := by
  rw [saving,logb_div (R_pos s a).ne' (R_pos t a).ne']
  change logb 2 ((place s a:ℝ)+1) - logb 2 ((place t a:ℝ)+1) = _
  rw [← rank_integral _ _ (place_le s a),← rank_integral _ _ (place_le t a),← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold test;ring

end Info.Rank
