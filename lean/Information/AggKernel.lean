import Information.AggSharp
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N d : ℕ} {ε : ℝ}
abbrev Samples (d : ℕ) := Bool × Fin d × Fin d

def state (z : Samples d) := z.2.1
def see (b : Bool) (z : Samples d) := if z.1 = b then z.2.1 else z.2.2

theorem reach (b : Bool) (i y : Fin d) :
    ∃ z : Samples d, state z = i ∧ see b z = y :=
  ⟨(!b,i,y),rfl,by cases b <;> simp [see]⟩

def kernel (r : ℝ) (i y : Fin d) := if y = i then 1-r else r / ((d:ℝ)-1)

theorem dreal (hd : 2 ≤ d) : (1:ℝ) < d := by exact_mod_cast hd

theorem kernel_pos (hd : 2 ≤ d) (he : 0 < ε) (hl : ε < 1) (i y : Fin d) :
    0 < kernel ε i y := by
  unfold kernel
  split
  · exact sub_pos.mpr hl
  · exact div_pos he (sub_pos.mpr (dreal hd))

theorem kernel_total (hd : 2 ≤ d) (r : ℝ) (i : Fin d) : ∑ y, kernel r i y = 1 := by
  let q := r / ((d:ℝ)-1)
  have e : ∀ y, kernel r i y = (if y = i then 1-r-q else 0) + q := by
    intro y
    simp only [kernel]
    split <;> unfold q <;> ring
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have he : ((d:ℝ)-1)*q = r := mul_div_cancel₀ _ (sub_pos.mpr (dreal hd)).ne'
  linarith

def paired (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1) : Law (Samples d) where
  mass z := kernel (2*ε) z.2.1 z.2.2 / (2*d)
  pos z := div_pos (kernel_pos hd (by positivity) hl _ _) (by have := dreal hd; positivity)
  total := by
    simp only [Fintype.sum_prod_type,← sum_div,kernel_total hd,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,Fintype.card_bool]
    norm_num
    have := dreal hd
    field_simp

variable (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1)

theorem joint_see (b : Bool) (i y : Fin d) :
    (∑ z, if state z = i ∧ see b z = y then paired hd he hl z else 0) =
    kernel ε i y / d := by
  have pos := dreal hd
  have e (t : Bool) : (∑ j, ∑ k, if state (t,j,k) = i ∧ see b (t,j,k) = y then
      paired hd he hl (t,j,k) else 0) =
      if t = b then (if i = y then 1 / (2*(d:ℝ)) else 0) else kernel (2*ε) i y / (2*d) := by
    simp only [state,see,paired,ite_and,← ite_sum_zero,sum_ite_eq',mem_univ,if_true]
    by_cases h : t = b
    · simp only [h,if_true,← ite_sum_zero,← sum_div,kernel_total hd]
    · simp [h]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,e]
  cases b <;> simp only [Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false]
  all_goals
    by_cases k : i = y
    · subst y
      simp [kernel]
      field_simp
      ring
    · simp [kernel,k,Ne.symm k]
      have hk := sub_pos.mpr pos
      field_simp
      ring

theorem observe (b : Bool) (z : Samples d) :
    atom (paired hd he hl) (see b) z = 1 / (d:ℝ) := by
  have e : atom (paired hd he hl) (see b) z = ∑ i : Fin d,
      ∑ w, if state w = i ∧ see b w = see b z then paired hd he hl w else 0 := by
    rw [sum_comm]
    simp only [ite_and,sum_ite_eq,mem_univ,if_true]
    unfold atom
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [e]
  have h (i : Fin d) : kernel ε i (see b z) = kernel ε (see b z) i := by
    simp only [kernel,eq_comm]
  simp only [joint_see,h,← sum_div,kernel_total hd]

theorem given (b : Bool) (z : Samples d) :
    prob (paired hd he hl) state (see b) z = kernel ε (state z) (see b z) := by
  rw [prob_eq,observe]
  have e : atom (paired hd he hl) (fun u => (state u,see b u)) z =
      kernel ε (state z) (see b z) / d := by
    simp only [atom,Prod.mk.injEq,joint_see]
  rw [e,div_div_div_cancel_right₀ (show (d:ℝ) ≠ 0 by have := dreal hd; positivity),div_one]

end Info.Rank.Sharp
