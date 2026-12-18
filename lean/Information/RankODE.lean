import Information.RankRidge

/-! The entropy and power-sum profiles are not polynomial on any open
    interval. For the latter use the top coefficient of a polynomial ODE. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Polynomial
open scoped Classical Topology ContDiff

def Ader (P : ℝ[X]) := P - X * P.derivative + P.derivative
def Bder (P : ℝ[X]) := P - X * P.derivative
def Lder (P : ℝ[X]) := X * P.derivative.derivative - X * (X * P.derivative.derivative)

lemma ode_degree {p : ℝ} (hp : 0 < p) (P : ℝ[X])
    (he : Lder P * P = Polynomial.C (p-1) * (Ader P * Bder P)) :
    P.derivative.derivative = 0 := by
  by_contra hn
  have h2 : 2 ≤ P.natDegree := by
    by_contra! h
    exact hn (iterate_derivative_eq_zero h)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h2
  have hd : P.natDegree = m+1+1 := by omega
  have hl : P.coeff (m+1+1) ≠ 0 := by
    rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
    exact fun e => by simp [e] at h2
  have h1 := natDegree_derivative_le P
  have h0 := natDegree_derivative_le P.derivative
  have hx (Q : ℝ[X]) : (X * Q).natDegree ≤ 1 + Q.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X])
  have hB : (Bder P).natDegree ≤ m+1+1 := by
    exact natDegree_sub_le _ _ |>.trans (max_le hd.le ((hx _).trans (by omega)))
  have hA : (Ader P).natDegree ≤ m+1+1 := by
    exact natDegree_add_le _ _ |>.trans (max_le hB (by omega))
  have hL : (Lder P).natDegree ≤ m+1+1 := by
    have hw := hx P.derivative.derivative
    exact natDegree_sub_le _ _ |>.trans (max_le (by omega) ((hx _).trans (by omega)))
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff ((m+1+1)+(m+1+1))) he
  dsimp only at hc
  rw [coeff_mul_of_natDegree_le hL hd.le, coeff_C_mul, coeff_mul_of_natDegree_le hA hB] at hc
  have h10 : P.derivative.coeff (m+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h00 : P.derivative.derivative.coeff (m+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Lder,Ader,Bder,coeff_sub,coeff_add,coeff_X_mul,h00,h10] at hc
  simp only [coeff_derivative,Nat.cast_add,Nat.cast_one] at hc
  have hpos : 0 < (P.coeff (m+1+1))^2 * ((m:ℝ)+1) * (1 + p*((m:ℝ)+1)) := by positivity
  linarith

def powerProfile (p x : ℝ) := (x^p + (1-x)^p)^(1/p)

lemma powerProfile_smooth (p : ℝ) : ContDiffOn ℝ ∞ (powerProfile p) (Set.Ioo 0 1) := by
  have ha : ContDiffOn ℝ ∞ (fun x : ℝ => x^p) (Set.Ioo 0 1) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hx => hx.1.ne')
  have hb : ContDiffOn ℝ ∞ (fun x : ℝ => (1-x)^p) (Set.Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne (fun _ hx => (sub_pos.mpr hx.2).ne')
  exact (ha.add hb).rpow_const_of_ne (fun x hx =>
    (add_pos (rpow_pos_of_pos hx.1 p) (rpow_pos_of_pos (sub_pos.mpr hx.2) p)).ne')

lemma powerProfile_slope {x p : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hp : 0 < p) (P : ℝ[X])
    (he : powerProfile p =ᶠ[𝓝 x] pe P) :
    0 < pe (Ader P) x ∧ 0 < pe (Bder P) x ∧
    log (pe (Ader P) x) - log (pe (Bder P) x) = (p-1)*(log x - log (1-x)) := by
  have h0 := hx.1
  have h1 := sub_pos.mpr hx.2
  have hP : 0 < pe P x := by rw [← he.eq_of_nhds]; unfold powerProfile; positivity
  have heq : (fun t => (pe P t)^p) =ᶠ[𝓝 x] fun t => t^p + (1-t)^p := by
    filter_upwards [he, isOpen_Ioo.mem_nhds hx] with t ht ht'
    have h := ht'.1
    have h' := sub_pos.mpr ht'.2
    rw [← ht, powerProfile, ← rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp.ne', rpow_one]
  have hD := ((pe_deriv P x).rpow_const (p:=p) (Or.inl hP.ne')).unique
    ((((hasDerivAt_id' x).rpow_const (p:=p) (Or.inl h0.ne')).add
      (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=p) (Or.inl h1.ne'))).congr_of_eventuallyEq heq)
  have hD' : pe P.derivative x * (pe P x)^(p-1) = x^(p-1) - (1-x)^(p-1) := by
    apply mul_left_cancel₀ hp.ne'
    linarith
  have hF := heq.eq_of_nhds
  have fac (t : ℝ) (ht : 0 < t) : t^(p-1)*t = t^p := by
    rw [← rpow_add_one ht.ne',sub_add_cancel]
  have ha : pe (Ader P) x * (pe P x)^(p-1) = x^(p-1) := by
    rw [show pe (Ader P) x = pe P x - x*pe P.derivative x + pe P.derivative x by simp [Ader, pe]]
    linarith [fac x h0, fac (pe P x) hP, fac (1-x) h1, congrArg (fun u => u*x) hD']
  have hb : pe (Bder P) x * (pe P x)^(p-1) = (1-x)^(p-1) := by
    rw [show pe (Bder P) x = pe P x - x*pe P.derivative x by simp [Bder, pe]]
    linarith [fac x h0, fac (pe P x) hP, fac (1-x) h1, congrArg (fun u => u*x) hD']
  have hp' : 0 < pe P x ^ (p-1) := by positivity
  have hA := pos_of_mul_pos_left (ha.symm ▸ rpow_pos_of_pos h0 (p-1) : 0 < pe (Ader P) x * _) hp'.le
  have hB := pos_of_mul_pos_left (hb.symm ▸ rpow_pos_of_pos h1 (p-1) : 0 < pe (Bder P) x * _) hp'.le
  refine ⟨hA,hB,?_⟩
  have hla := congrArg log ha
  have hlb := congrArg log hb
  rw [log_mul hA.ne' hp'.ne', log_rpow h0] at hla
  rw [log_mul hB.ne' hp'.ne', log_rpow h1] at hlb
  linarith

lemma powerProfile_ode {x p : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hp : 0 < p) (P : ℝ[X])
    (he : powerProfile p =ᶠ[𝓝 x] pe P) :
    pe (Lder P * P) x = pe (Polynomial.C (p-1) * (Ader P * Bder P)) x := by
  have h1 : (fun t => log (pe (Ader P) t) - log (pe (Bder P) t)) =ᶠ[𝓝 x]
      fun t => (p-1)*(log t - log (1-t)) := by
    filter_upwards [he.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hx] with t ht ht'
    exact (powerProfile_slope ht' hp P ht).2.2
  obtain ⟨ha,hb,_⟩ := powerProfile_slope hx hp P he
  have hu := hx.1
  have hv := sub_pos.mpr hx.2
  have hl := ((pe_deriv (Ader P) x).log ha.ne').sub ((pe_deriv (Bder P) x).log hb.ne')
  have hr := (((hasDerivAt_id' x).log hu.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log hv.ne')).const_mul (p-1)
  have h := hl.unique (hr.congr_of_eventuallyEq h1)
  field_simp at h
  simp only [pe,Ader,Bder,Lder,derivative_add,derivative_sub,derivative_mul,derivative_X,
    eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one] at h ⊢
  linarith

theorem power_nonpoly {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) : SmoothNP (powerProfile p) := by
  refine ⟨powerProfile_smooth p,fun x hx P he => ?_⟩
  have h : Lder P * P = Polynomial.C (p-1) * (Ader P * Bder P) := by
    apply poly_eq_local (x:=x)
    filter_upwards [he.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hx] with t ht ht'
    exact powerProfile_ode ht' hp P ht
  obtain ⟨ha,hb,_⟩ := powerProfile_slope hx hp P he
  have hd := ode_degree hp P h
  have hh := congrArg (fun Q => pe Q x) h
  simp only [pe,Lder,hd,mul_zero,sub_zero,zero_mul,eval_zero,eval_mul,eval_C] at hh
  exact mul_ne_zero (sub_ne_zero.mpr hp1) (mul_pos ha hb).ne' hh.symm

end Info.Rank
