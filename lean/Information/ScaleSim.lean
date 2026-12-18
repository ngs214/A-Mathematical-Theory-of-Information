import Information.ScaleReject

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

theorem simErr_unit (A : Chan) (n : ℕ+) : simErr A n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨loss_nonneg _ _ _,?_⟩
  obtain ⟨C,_,he⟩ := (loss_game 1 (J n).W A.W).1
  apply he.ge.trans
  apply peak_le
  rintro ⟨x,E⟩
  have hh : 0 ≤ (C x).mass E := sum_nonneg fun _ _ => Law.nonneg _ _
  exact (sub_le_self _ (mul_nonneg zero_le_one hh)).trans (Law.mass_le _ _)

theorem code_upper (A : Chan) (n : ℕ+) : simErr A n ≤ pm A (2*n+1) := by
  have h0 := simErr_unit A n
  have hroot : simErr A n ∈ Set.Icc ((0:ℝ)^n.val) ((1:ℝ)^n.val) := by
    simpa [zero_pow n.pos.ne'] using h0
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (f:=fun t : ℝ => t^n.val) zero_le_one
    ((continuous_id.pow n.val).continuousOn) hroot
  have he' : simErr A n = a^n.val := he.symm
  obtain ⟨D,hD⟩ := dual_witness (geom a n.val) (J 1).W A.W
  have hd : a^n.val ≤ dot D.matrix A.W - geom a n.val * blind A D :=
    he'.ge.trans ((reject_price A n ha.1 he').trans hD)
  have hu : 0 ≤ blind A D := (sum_nonneg fun x _ => D.nonneg x (Classical.choice A.ny)).trans
    (blind_col A D _)
  have hub : blind A D ≤ 1-a := by
    apply le_of_mul_le_mul_left _ (geom_pos ha.1 n)
    rw [geom_mul]
    linarith [task_bound A D]
  rw [he']
  exact (geom_price n.val ha.1 hu hub).trans
    ((mul_le_mul_of_nonneg_right (by linarith : a^n.val + geom a n.val * blind A D ≤ dot D.matrix A.W)
      (pow_nonneg (show 0 ≤ 1-blind A D by linarith [ha.1]) _)).trans
      (code_geometric A D (by linarith [ha.1]) n))

theorem code_upper_even (A : Chan) (n : ℕ+) : simErr A n ≤ pm A (2*n) :=
  (code_upper A n).trans (pm_antitone A (show (2*n).val ≤ (2*n).val + 1 from Nat.le_succ _))

theorem list_sim (A : Chan) (m n : ℕ+) :
    pm A m - n.val / (m.val:ℝ) ≤ simErr A n ∧
    simErr A n ≤ pm A (2*n+1) ∧ pm A (2*n+1) ≤ pm A (2*n) :=
  ⟨code_lower A m n,code_upper A n,pm_antitone A
    (show (2*n).val ≤ (2*n).val + 1 from Nat.le_succ _)⟩

end Info.Scale
