import Information.SmallBudget
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

theorem tail_positive (A : Chan) (k : ℕ) :
    0 < prob A {i | k ≤ i} := by
  rw [law_tail]
  let m := powTwo k
  let j : Fin m := ⟨0,m.pos⟩
  let x := Classical.arbitrary A.X
  apply lt_of_lt_of_le _ ((pm_best A m).2 (fun _ => x) (fun _ => j))
  simp only [hit,Law.total]
  exact div_pos one_pos (Nat.cast_pos.mpr m.pos)

theorem no_single_encoder (A : Chan) (M : ℕ+) (e : Fin M → A.X) :
    ∃ k : ℕ, atRate A 1 e k = 0 ∧ 0 < prob A {i | k ≤ i} := by
  obtain ⟨k,hk⟩ := exists_nat_gt (bits M.val)
  refine ⟨k,?_,tail_positive A k⟩
  have he (i : Fin M) (y : A.Y) : ¬ (k:ℝ) ≤ Z A 1 e i y := by
    have hh := G_bound A e i y
    have hm : (0:ℝ) < M.val := Nat.cast_pos.mpr M.pos
    have hp : (1:ℝ) ≤ G A e i y := Nat.one_le_cast.mpr hh.1
    have hv : 0 < (G A e i y:ℝ) := one_pos.trans_le hp
    have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (div_pos hm hv)
      (div_le_self hm.le hp)
    simp only [Z,Nat.cast_one,div_one]
    exact not_le.mpr (lt_of_le_of_lt hu hk)
  simp [atRate,he,Law.mass]
end Info.Scale
