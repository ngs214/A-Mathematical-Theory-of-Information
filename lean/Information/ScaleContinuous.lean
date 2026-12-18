import Information.ScaleDeriv

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
variable (A : Chan) (Q : Law A.X) (y : A.Y) {q : ℝ}
  {ι : Type} {l : Filter ι} {P : ι → Law A.X} {p : ι → ℝ}

def slopeBound := peak (fun x => |log ((A.W x).p y)|)

theorem ratio_bound (a : ℝ) :
    |slope A Q y a / base A Q y a| ≤ slopeBound A y := by
  have hb : 0 ≤ slopeBound A y := (abs_nonneg _).trans
    (le_peak (fun x => |log ((A.W x).p y)|) (Classical.arbitrary _))
  rcases (base_nn A Q y a).eq_or_lt with h|h
  · simpa [← h] using hb
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,base,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  have hh := mul_nonneg (Q.nonneg i) (rpow_nonneg ((A.W i).nonneg y) a)
  rw [abs_mul,abs_of_nonneg hh,mul_comm (slopeBound A y)]
  exact mul_le_mul_of_nonneg_left (le_peak (fun x => |log ((A.W x).p y)|) i) hh

theorem tend_base (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => base A (P i) y (p i)) l (𝓝 (base A Q y q)) := by
  unfold base
  apply tendsto_finset_sum
  intro x _
  exact ((p_cont x).tendsto Q |>.comp hP).mul
    (tendsto_const_nhds.rpow hp (Or.inr hq))

theorem tend_root (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => root A (P i) y (p i)) l (𝓝 (root A Q y q)) :=
  (tend_base A Q y hP hp hq).rpow (tendsto_const_nhds.div hp hq.ne')
    (Or.inr (one_div_pos.mpr hq))

theorem tend_psi (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => Psi A (P i) (p i)) l (𝓝 (Psi A Q q)) :=
  tendsto_finset_sum (f:=fun y i => root A (P i) y (p i)) _
    (fun y _ => tend_root A Q y hP hp hq)

theorem tend_Droot (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => Droot A (P i) y (p i)) l (𝓝 (Droot A Q y q)) := by
  have ht := tend_root A Q y hP hp hq
  apply Tendsto.div _ hp hq.ne'
  refine Tendsto.sub ?_ ((continuous_mul_log.tendsto _).comp ht)
  rcases (base_nn A Q y q).eq_or_lt with h|h
  · have hr : root A Q y q = 0 := by rw [root,← h,zero_rpow (one_div_pos.mpr hq).ne']
    rw [hr, zero_mul]
    rw [hr] at ht
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simp only [Function.comp_def]
    refine squeeze_zero (fun _ => abs_nonneg _) ?_
      (show Tendsto (fun i => |root A (P i) y (p i)| * slopeBound A y) l (𝓝 0)
        by simpa using ht.abs.mul_const (slopeBound A y))
    intro i
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ratio_bound A _ _ _) (abs_nonneg _)
  · refine ht.mul (Tendsto.div ?_ (tend_base A Q y hP hp hq) h.ne')
    unfold slope
    apply tendsto_finset_sum
    intro x _
    exact (((p_cont x).tendsto Q |>.comp hP).mul
      (tendsto_const_nhds.rpow hp (Or.inr hq))).mul_const _

theorem tend_Dbits (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => Dbits A (P i) (p i)) l (𝓝 (Dbits A Q q)) :=
  ((tendsto_finset_sum (f:=fun y i => Droot A (P i) y (p i)) _
    (fun y _ => tend_Droot A Q y hP hp hq)).div (tend_psi A Q hP hp hq)
      (psi_pos A Q hq).ne').div_const _

theorem mean_Ip (hq : 0 < q) :
    ∃ c ∈ Set.Icc (min q 1) (max q 1), Ip A Q q = q * Dbits A Q c := by
  have hm {a b : ℝ} (ha : 0 < a) (h : a < b) :=
    exists_hasDerivAt_eq_slope (fun p => bits (Psi A Q p)) (Dbits A Q) h
      (fun x hx => (bits_deriv A Q (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => bits_deriv A Q (ha.trans hx.1))
  rcases lt_trichotomy q 1 with h|h|h
  · obtain ⟨c,hc,he⟩ := hm hq h
    rw [min_eq_left h.le,max_eq_right h.le]
    refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
    dsimp only at he
    rw [Ip,if_neg h.ne,he,psi_one,show bits 1 = 0 by simp [bits],zero_sub,
      ← neg_sub q 1,neg_div_neg_eq]
    ring
  · subst q
    exact ⟨1, by simp, by simp [Ip,derivative_one]⟩
  · obtain ⟨c,hc,he⟩ := hm zero_lt_one h
    rw [min_eq_right h.le,max_eq_left h.le]
    refine ⟨c,⟨hc.1.le,hc.2.le⟩,?_⟩
    dsimp only at he
    rw [Ip,if_neg h.ne',he,psi_one,show bits 1 = 0 by simp [bits],sub_zero]
    ring

theorem tend_Ip (hP : Tendsto P l (𝓝 Q)) (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => Ip A (P i) (p i)) l (𝓝 (Ip A Q q)) := by
  by_cases h : q = 1
  · subst q
    let c (i : ι) := if h : 0 < p i then (mean_Ip A (P i) h).choose else 1
    have he : ∀ᶠ i in l, c i ∈ Set.Icc (min (p i) 1) (max (p i) 1) ∧
        Ip A (P i) (p i) = p i * Dbits A (P i) (c i) := by
      filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one)] with i hi
      dsimp [c]
      rw [dif_pos hi]
      exact (mean_Ip A _ hi).choose_spec
    have hc : Tendsto c l (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun i => min (p i) 1) l (𝓝 1) from by simpa using hp.min (tendsto_const_nhds (x:=(1:ℝ))))
        (show Tendsto (fun i => max (p i) 1) l (𝓝 1) from by simpa using hp.max (tendsto_const_nhds (x:=(1:ℝ))))
      · exact he.mono fun i hi => hi.1.1
      · exact he.mono fun i hi => hi.1.2
    have hlim := hp.mul (tend_Dbits A Q hP hc zero_lt_one)
    rw [one_mul,derivative_one] at hlim
    rw [Ip,if_pos rfl]
    exact hlim.congr' (he.mono fun i hi => hi.2.symm)
  rw [Ip,if_neg h]
  have hlog := ((tend_psi A Q hP hp hq).log (psi_pos A Q hq).ne').div_const (log 2)
  apply ((hp.div (hp.sub tendsto_const_nhds) (sub_ne_zero.mpr h)).mul hlog).congr'
  filter_upwards [hp.eventually (eventually_ne_nhds h)] with i hi
  rw [Ip,if_neg hi]
  rfl

theorem Ip_cont (hq : 0 < q) : Continuous (fun P => Ip A P q) :=
  continuous_iff_continuousAt.mpr fun P => tend_Ip A P tendsto_id tendsto_const_nhds hq

theorem cap_max (hq : 0 < q) :
    IsGreatest (Set.range (fun P => Ip A P q)) (Cp A q) :=
  (isCompact_range (Ip_cont A hq)).isGreatest_sSup (Set.range_nonempty _)

theorem Ip_le (hq : 0 < q) : Ip A Q q ≤ Cp A q := (cap_max A hq).2 ⟨Q,rfl⟩

theorem at_cap (hq : 0 < q) : ∃ P, Ip A P q = Cp A q := (cap_max A hq).1

theorem tend_Cp (hp : Tendsto p l (𝓝 q)) (hq : 0 < q) :
    Tendsto (fun i => Cp A (p i)) l (𝓝 (Cp A q)) := by
  let f (x : Set.Ioi (0:ℝ)) (P : Law A.X) := Ip A P x.val
  have hf : Continuous ↿f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact tend_Ip A _ (continuous_snd.tendsto x)
      ((continuous_subtype_val.comp continuous_fst).tendsto x) x.1.property
  have hg : Continuous (fun x : Set.Ioi (0:ℝ) => Cp A x.val) := by
    simpa [Cp,f,Set.image_univ] using
      (isCompact_univ (X:=Law A.X)).continuous_sSup (f:=f) hf
  let g (i : ι) : Set.Ioi (0:ℝ) := if h : 0 < p i then ⟨p i,h⟩ else ⟨q,hq⟩
  have he : ∀ᶠ i in l, p i = (g i).val := by
    filter_upwards [hp.eventually (lt_mem_nhds hq)] with i hi
    simp [g,hi]
  have ht : Tendsto g l (𝓝 ⟨q,hq⟩) := tendsto_subtype_rng.mpr (hp.congr' he)
  exact ((hg.tendsto _).comp ht).congr' (he.mono fun i hi => congrArg (Cp A) hi.symm)

theorem cap_one :
    Tendsto (Cp A) (𝓝 1) (𝓝 (sSup (Set.range (mutualInfo A)))) := by
  simpa [Cp,Ip] using tend_Cp A (show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id) zero_lt_one

end Info.Scale
