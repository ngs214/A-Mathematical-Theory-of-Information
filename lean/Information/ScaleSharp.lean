import Information.AggHarmonic

noncomputable section
open Finset Real
open scoped Classical
namespace Info.Rank.Sharp

variable {I : Type} [Fintype I] {q : Law I} {d N m : ℕ} {ε : ℝ}

theorem exponent_H (hd : 0 < d) (hn : 0 < N) :
    (2:ℝ)^(logb 2 (h (N*d) / h N)) = H d N := by
  rw [rpow_logb (by norm_num) (by norm_num) (div_pos (h_pos (Nat.mul_pos hn hd)) (h_pos hn)),
    H,Nat.mul_comm N d]

/-- A wrong observation gives the explicit lower bound even without a smallness
    condition comparing the light and heavy posterior probabilities. -/
theorem light_defect_bound {hd : 2 ≤ d} {he : 0 < ε} {hl : 2*ε < 1} {b : Bool}
    (s : Orders (paired hd he hl) state (see b) N) (z : Samples d × Fin N)
    (hz : see b z.1 ≠ state z.1) :
    ((d:ℝ)-1) / (ε*N*d) ≤ (2:ℝ)^D s z := by
  have hr := R_cap s z (fun y => (dim_see b y).le)
  have hj : 1 ≤ idx z.2 := by unfold idx; simp
  have hN : 0 < N := z.2.pos
  have hδ := sub_pos.mpr (dreal hd)
  have hk := R_pos s z
  rw [D_power,given,kernel,if_neg hz,div_div_eq_mul_div,div_div]
  have hd' : 0 < (d:ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((d:ℝ)-1) * (ε*((d:ℝ)*N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr he.le) hδ.le
    _ = ((d:ℝ)-1) * (ε*N*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ.le hj) (by positivity)

/-- Equality at the first auxiliary symbol forces equality at each step in
    the floor-sum estimate, even if several priorities tie. -/
theorem first_floors (s : Sorted (priority q N)) (hn : 0 < N)
    (i : I) (he : defect q s (i,first hn) = 0) :
    1 / q i = s.rank (i,first hn) ∧
    s.rank (i,first hn) = ∑ k, (⌊q k / q i⌋₊:ℝ) ∧
    (∑ k, (⌊q k / q i⌋₊:ℝ)) = ∑ k, q k / q i ∧
    (∑ k, q k / q i) = 1 / q i := by
  have h1 := first_rank s hn i he
  have h2 : (∑ k, (⌊q k / q i⌋₊:ℝ)) = ∑ k, q k / q i := by
    apply sum_congr rfl
    intro k _
    obtain ⟨n,_,hk⟩ := integer_ratio s hn i he k
    rw [hk,Nat.floor_natCast]
  have h3 : (∑ k, q k / q i) = 1 / q i := by rw [← sum_div,q.total]
  exact ⟨h1.symm,h1.trans (h2.trans h3).symm,h2,h3⟩

theorem light_steps (hm : 0 < m)
    (s : Orders (lights hm) id id N)
    (t : Orders (lights hm) id (blind (Option (Fin m))) N)
    (i : Fin m) (j : Fin N) (he : (N:ℝ)/m < idx j) :
    R t (some i,j) < 2*m*idx j ∧
    err s t (some i,j) = logb 2 (4*m*idx j / R t (some i,j)) ∧
    1 < err s t (some i,j) := by
  have k : (N:ℝ) < (m:ℝ)*idx j := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp he
  have h : R t (some i,j) < 2*m*idx j := by linarith [light_bound hm t i j]
  have ee : err s t (some i,j) = logb 2 (4*m*idx j / R t (some i,j)) := by
    have e : (2:ℝ)^D t (some i,j) = 4*m*idx j / R t (some i,j) := by
      rw [D_power,blind_prob]
      simp only [lights,Option.some_ne_none,if_false,div_div_eq_mul_div,div_one]
      ring
    rw [err_eq,perfect_D,sub_zero,← e,logb_rpow (by norm_num) (by norm_num)]
  refine ⟨h,ee,?_⟩
  rw [ee]
  apply (lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2)
    (div_pos (by have := idx_pos j; positivity) (R_pos _ _))).mpr
  rw [rpow_one,lt_div_iff₀ (R_pos _ _)]
  linarith

/-- Joint law of the pair of reports. The two off-diagonal branches each
    receive ε divided equally among the d-1 alternative reports. -/
theorem three_branches (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1) (i a b : Fin d) :
    (∑ z, if state z = i ∧ see true z = a ∧ see false z = b then paired hd he hl z else 0)
    = (if a = i ∧ b = i then (1-2*ε)/d else
       if a = i ∨ b = i then ε/((d:ℝ)*(d-1)) else 0) := by
  have hδ := sub_pos.mpr (dreal hd)
  have hd' : (0:ℝ)<d := by linarith
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,state,see,paired,ite_and,
    ← ite_sum_zero,sum_ite_eq',mem_univ,if_true,Bool.false_eq_true,Bool.true_eq_false,ite_false]
  by_cases ha : a = i <;> by_cases hb : b = i
  all_goals
    simp [kernel,ha,hb,eq_comm (a:=i)] <;> field_simp <;> ring

theorem pair_state (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1) (i : Fin d) :
    (∑ z, if state z = i then paired hd he hl z else 0) = 1 / (d:ℝ) := by
  have h : (∑ z, if state z = i then paired hd he hl z else 0) = ∑ y : Fin d,
      ∑ z, if state z = i ∧ see true z = y then paired hd he hl z else 0 := by
    rw [sum_comm]
    simp [ite_and,← ite_sum_zero]
  rw [h]
  simp only [joint_see,← sum_div,kernel_total hd]

theorem near_unshifted {hd : 2 ≤ d} {he : 0 < ε} {hl : 2*ε < 1} (hn : 0 < N)
    (s : Orders (paired hd he hl) state (see true) N)
    (t : Orders (paired hd he hl) state (see false) N)
    (hs : ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ)) :
    let q := (paired hd he hl).pair (aux hn)
    q.mean (fun z => (2:ℝ)^|err s t z|) =
      (1-ε)*q.mean (fun z => (2:ℝ)^D s z + (2:ℝ)^D t z) - 1 ∧
    q.mean (fun z => (2:ℝ)^|err s t z|) = 2*(1-ε)*H d N - 1 := by
  intro q
  have h : q.mean (fun z => (2:ℝ)^|err s t z|) =
      (1-ε)*q.mean (fun z => (2:ℝ)^D s z + (2:ℝ)^D t z) - 1 := by
    rw [← Law.mean_smul,← q.mean_const 1,← Law.mean_sub]
    apply congrArg q.mean
    funext z
    rw [err_eq,q.mean_const]
    have a := both_exact (by linarith) (heavy_min s t z hs)
    unfold both at a
    linarith
  refine ⟨h,?_⟩
  rw [h,Law.mean_add]
  unfold q
  rw [full_D s hn (dim_see true),full_D t hn (dim_see false)]
  ring

end Info.Rank.Sharp
