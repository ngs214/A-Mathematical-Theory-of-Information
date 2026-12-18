import Information.AggEndpoint
noncomputable section
open Real Finset
open scoped Classical
namespace Info.Agg

variable {I : Type} [Fintype I]
variable {r x y : ℝ}

theorem affine_total (P Q : Law I) (r : ℝ) :
    ∑ i, (r*P.p i + (1-r)*Q.p i) = 1 := by
  rw [sum_add_distrib,← mul_sum,← mul_sum,P.total,Q.total]
  ring

theorem ratio_pow (r : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    y*(1+(x/y-1))^r = x^r*y^(1-r) ∧
    y*(1+r*(x/y-1)) = r*x+(1-r)*y := by
  rw [add_sub_cancel,div_rpow hx hy.le,rpow_sub hy,rpow_one]
  constructor <;> field_simp <;> ring

theorem below_tangent (h : 0 < r) (h' : r < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x ≠ y) :
    x^r * y^(1-r) < r*x + (1-r)*y := by
  rcases hy.eq_or_lt with k|k
  · rw [← k,zero_rpow (sub_pos.mpr h').ne',mul_zero,mul_zero,add_zero]
    exact mul_pos h (hx.lt_of_ne (k ▸ e.symm))
  obtain ⟨a,b⟩ := ratio_pow r hx k
  rw [← a,← b]
  exact mul_lt_mul_of_pos_left (rpow_one_add_lt_one_add_mul_self
    (by linarith [div_nonneg hx k.le]) (sub_ne_zero.mpr (mt (div_eq_one_iff_eq k.ne').mp e)) h h') k

theorem above_tangent (h : 1 < r) (hx : 0 ≤ x) (hy : 0 < y) (e : x ≠ y) :
    r*x + (1-r)*y < x^r * y^(1-r) := by
  obtain ⟨a,b⟩ := ratio_pow r hx hy
  rw [← a,← b]
  exact mul_lt_mul_of_pos_left (one_add_mul_self_lt_rpow_one_add
    (by linarith [div_nonneg hx hy.le]) (sub_ne_zero.mpr (mt (div_eq_one_iff_eq hy.ne').mp e)) h) hy

theorem same_entry (h : 0 < r) (hx : 0 ≤ x) : x^r * x^(1-r) = x := by
  rcases hx.eq_or_lt with e|e
  · rw [← e,zero_rpow h.ne',zero_mul]
  rw [← rpow_add e,add_sub_cancel,rpow_one]

theorem distinct {P Q : Law I} (h : P ≠ Q) : ∃ i, P.p i ≠ Q.p i := by
  by_contra! he
  cases P; cases Q
  exact h (by congr;exact funext he)

theorem same (P : Law I) (r : ℝ) : zExt P P r = 1 := by
  have he (i : I) : P.p i ^ r * P.p i ^ (1-r) = P.p i := by
    rcases (P.nonneg i).eq_or_lt with h|h
    · by_cases hr : r = 0
      · simp [hr]
      · rw [← h,zero_rpow hr,zero_mul]
    rw [← rpow_add h,add_sub_cancel,rpow_one]
  have hn : ¬ singular P P := by rintro ⟨i,h,k⟩; exact h.ne' k
  simp [zExt,hn,zFinite,he,P.total]

theorem interior {P Q : Law I} (h : 0 < r) (h' : r < 1) (e : P ≠ Q) :
    zExt P Q r < 1 := by
  rw [zExt,if_neg (by simp [not_lt_of_ge h'.le,not_lt_of_ge h.le]),← EReal.coe_one,
    EReal.coe_lt_coe_iff]
  obtain ⟨i,hi⟩ := distinct e
  apply lt_of_lt_of_eq _ (affine_total P Q r)
  apply sum_lt_sum _ ⟨i,mem_univ i,below_tangent h h' (P.nonneg i) (Q.nonneg i) hi⟩
  intro j _
  by_cases k : P.p j = Q.p j
  · rw [k,same_entry h (Q.nonneg j)]
    linarith
  exact (below_tangent h h' (P.nonneg j) (Q.nonneg j) k).le

theorem exterior {P Q : Law I} (h : 1 < r) (e : P ≠ Q) : 1 < zExt P Q r := by
  by_cases hq : singular P Q
  · rw [zExt,if_pos (Or.inl ⟨h,hq⟩)]
    exact EReal.coe_lt_top 1
  have hr := zero_lt_one.trans h
  rw [zExt,if_neg (by simp [hq,not_lt_of_ge hr.le]),← EReal.coe_one,EReal.coe_lt_coe_iff]
  have he : ∀ i, P.p i ≠ Q.p i → 0 < Q.p i := by
    intro i hi
    rcases (Q.nonneg i).eq_or_lt with k|k
    · exact False.elim (hq ⟨i,(P.nonneg i).lt_of_ne (fun u => hi (u.symm.trans k)),k.symm⟩)
    exact k
  obtain ⟨i,hi⟩ := distinct e
  apply lt_of_eq_of_lt (affine_total P Q r).symm
  apply sum_lt_sum _ ⟨i,mem_univ i,above_tangent h (P.nonneg i) (he i hi) hi⟩
  intro j _
  by_cases k : P.p j = Q.p j
  · rw [k,same_entry hr (Q.nonneg j)]
    linarith
  exact (above_tangent h (P.nonneg j) (he j k) k).le

theorem price_sign (P Q : Law I) (r : ℝ) (h₀ : r ≠ 0) (h₁ : r ≠ 1) :
    (P = Q → zExt P Q r = 1) ∧
    (P ≠ Q → (r*(r-1) < 0 → zExt P Q r < 1) ∧ (0 < r*(r-1) → 1 < zExt P Q r)) := by
  refine ⟨fun e => by subst Q; exact same _ _,fun e => ?_⟩
  rcases lt_or_gt_of_ne h₀ with h|h
  · have k := mul_pos_of_neg_of_neg h (show r-1 < 0 by linarith)
    exact ⟨fun he => (k.asymm he).elim,fun _ => by rw [z_swap]; exact exterior (by linarith) e.symm⟩
  rcases lt_or_gt_of_ne h₁ with k|k
  · have n := mul_neg_of_pos_of_neg h (sub_neg.mpr k)
    exact ⟨fun _ => interior h k e,fun he => (n.asymm he).elim⟩
  exact ⟨fun he => ((mul_pos h (sub_pos.mpr k)).asymm he).elim,fun _ => exterior k e⟩

end Info.Agg
