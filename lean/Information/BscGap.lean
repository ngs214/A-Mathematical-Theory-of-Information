import Information.Bsc
import Information.BscSeries
noncomputable section
open Real Finset Filter
open scoped Classical Topology
namespace Info.Rank.Bsc
variable {a : ℝ} (ha : 0 < a) (hb : a < 1/2)

theorem constant_mean (s : Orders (channel ha hb) X U 1)
    (t : Orders (channel ha hb) X Y 1) :
    ((channel ha hb).pair (aux (by decide : 0 < 1))).mean (saving s t) = a := by
  have p := before ha hb s
  obtain ⟨e,g⟩ := after ha hb t false
  obtain ⟨f,h⟩ := after ha hb t true
  have b : R s ((true,true),0) = R s ((true,false),0) := rfl
  have c : R s ((false,true),0) = R s ((false,false),0) := rfl
  have e' : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
  have he : aux (by decide : 0 < 1) 0 = 1 := by simp [aux,h_eq,idx]
  have g' : R t ((true,false),0) = 2 := g
  have h' : R t ((false,true),0) = 2 := h
  rw [Law.pair_mean]
  simp only [Law.mean,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_one,he,one_mul,
    saving,logb_div (R_pos s _).ne' (R_pos t _).ne',e,f,g',h',b,c,e',Real.logb_one]
  simp only [channel,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false]
  linarith

theorem strict_gap (ha : 0 < a) (h : a ≤ 1/16) : mean a < a := by
  have t := (abs_le.mp (fourth ha (by linarith))).2
  have l : 0 < log 2 := log_pos (by norm_num)
  have le : 1/2 ≤ log 2 := by
    have z := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at z ⊢
    linarith
  have hsq : a^2 ≤ 1/256 := by nlinarith
  have h4 : a^4 ≤ a^2/256 := by nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]
  apply lt_of_le_of_lt (show mean a ≤ (40*a^4+2*a^2) / log 2 by rw [add_div];exact sub_le_iff_le_add.mp t)
  rw [div_lt_iff₀ l]
  nlinarith [mul_le_mul_of_nonneg_left le ha.le,mul_le_mul_of_nonneg_left h ha.le]

theorem eventual_gap (h : a ≤ 1/16) (s : ∀ n, Orders (channel ha hb) X U (n+1))
    (t : ∀ n, Orders (channel ha hb) X Y (n+1)) :
    ∀ᶠ n in atTop, ((channel ha hb).pair (aux (Nat.succ_pos n))).mean (saving (s n) (t n))
      < ((channel ha hb).pair (aux (Nat.succ_pos 0))).mean (saving (s 0) (t 0)) := by
  rw [constant_mean]
  exact (harmonic_mean ha hb s t).eventually (gt_mem_nhds (strict_gap ha h))
end Info.Rank.Bsc
