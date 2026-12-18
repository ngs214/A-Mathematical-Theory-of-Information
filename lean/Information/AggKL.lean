import Information.AggSign
import Information.AggPrice
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
namespace Info.Agg

variable {I : Type} [Fintype I] {P Q : Law I}

def rel (P Q : Law I) := ∑ i, P.p i * logb 2 (P.p i / Q.p i)

def D1 (P Q : Law I) : EReal := if singular P Q then ⊤ else (rel P Q : ℝ)

theorem ratio_bound (P Q : Law I) : ∑ i, Q.p i * (P.p i / Q.p i) ≤ 1 ∧
    (¬ singular P Q → ∑ i, Q.p i * (P.p i / Q.p i) = 1) := by
  have hh (i : I) : Q.p i * (P.p i / Q.p i) ≤ P.p i := by
    by_cases hi : Q.p i = 0
    · rw [hi,zero_mul]; exact P.nonneg i
    rw [mul_div_cancel₀ _ hi]
  refine ⟨(sum_le_sum fun i _ => hh i).trans_eq P.total,fun h => ?_⟩
  refine Eq.trans ?_ P.total
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : P.p i = 0
  · simp [hi]
  exact mul_div_cancel₀ _ (fun e => h ⟨i,(P.nonneg i).lt_of_ne (Ne.symm hi),e⟩)

theorem gap_nn (P Q : Law I) (s : ℝ) :
    0 ≤ min 1 s - lPrice P Q s := by
  apply sub_nonneg.mpr
  apply le_min
  · exact (sum_le_sum fun i _ => min_le_left _ _).trans_eq P.total
  · exact (sum_le_sum fun i _ => min_le_right _ _).trans_eq (by rw [← mul_sum,Q.total,mul_one])

theorem KL_integral (h : ¬ singular P Q) :
    Integrable (fun t : ℝ => min 1 ((2:ℝ)^t) - lPrice P Q ((2:ℝ)^t)) ∧
    (∫ t : ℝ, min 1 ((2:ℝ)^t) - lPrice P Q ((2:ℝ)^t)) = rel P Q := by
  let g := fun i (t : ℝ) => P.p i * (psi ((2:ℝ)^t) 0 - psi ((2:ℝ)^t) (logb 2 (P.p i/Q.p i)))
  have hg : ∀ i ∈ univ, Integrable (g i) :=
    fun i _ => (signed _ _).1.const_mul _
  have he (i : I) (s : ℝ) (hs : 0 ≤ s) :
      P.p i * psi s (logb 2 (P.p i/Q.p i)) = min (P.p i) (s*Q.p i) := by
    rcases (P.nonneg i).eq_or_lt with e|e
    · rw [← e,zero_mul,min_eq_left (mul_nonneg hs (Q.nonneg i))]
    exact price_identity _ _ _ e.le ((Q.nonneg i).lt_of_ne (fun k => h ⟨i,e,k.symm⟩)) hs
  have eq : (fun t : ℝ => min 1 ((2:ℝ)^t) - lPrice P Q ((2:ℝ)^t)) =
      fun t => ∑ i, g i t := by
    funext t
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul,lPrice,
      fun i => he i ((2:ℝ)^t) (by positivity)]
    simp [psi]
  rw [eq]
  refine ⟨integrable_finset_sum _ hg,?_⟩
  rw [integral_finset_sum _ hg,rel]
  exact sum_congr rfl fun i _ => by unfold g; rw [integral_const_mul,(signed _ _).2,sub_zero]

theorem KL_positive (h : P ≠ Q) : 0 < D1 P Q := by
  rw [D1]
  split
  · exact EReal.coe_lt_top 0
  next hq =>
    rw [← EReal.coe_zero,EReal.coe_lt_coe_iff]
    have str (i : I) (hi : P.p i ≠ Q.p i) :
        (P.p i - Q.p i) / log 2 < P.p i * logb 2 (P.p i/Q.p i) := by
      have hl : 0 < log 2 := log_pos (by norm_num)
      rw [logb,← mul_div_assoc,div_lt_div_iff_of_pos_right hl]
      rcases (P.nonneg i).eq_or_lt with hp|hp
      · rw [← hp,zero_mul]
        exact sub_lt_self _ ((Q.nonneg _).lt_of_ne (fun e => hi (hp.symm.trans e)))
      have hk := (Q.nonneg i).lt_of_ne (fun e => hq ⟨i,hp,e.symm⟩)
      have hh := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hk hp)
        (mt (div_eq_one_iff_eq hp.ne').mp hi.symm)) hp
      rw [log_div hk.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hh
      rw [log_div hp.ne' hk.ne']
      linarith
    obtain ⟨i,hi⟩ := distinct h
    have hu : (∑ i, (P.p i-Q.p i) / log 2) < rel P Q := by
      apply sum_lt_sum _ ⟨i,mem_univ _,str i hi⟩
      intro j _
      by_cases he : P.p j = Q.p j
      · rw [he,sub_self,zero_div]
        rcases (Q.nonneg j).eq_or_lt with e|e
        · rw [← e,zero_mul]
        rw [div_self e.ne',logb_one,mul_zero]
      exact (str _ he).le
    rwa [← sum_div,sum_sub_distrib,P.total,Q.total,sub_self,zero_div] at hu

theorem KL_same (P : Law I) : D1 P P = 0 := by
  have h : ¬ singular P P := by rintro ⟨i,h,k⟩; exact h.ne' k
  rw [D1,if_neg h,rel,sum_eq_zero, EReal.coe_zero]
  intro i _
  rcases (P.nonneg i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
  rw [div_self hi.ne',logb_one,mul_zero]

theorem KL_infinite (h : singular P Q) :
    (∫⁻ t : ℝ, ENNReal.ofReal (min 1 ((2:ℝ)^t) - lPrice P Q ((2:ℝ)^t))) = ⊤ := by
  obtain ⟨i,hi,k⟩ := h
  let c := ENNReal.ofReal (P.p i)
  have he : (∫⁻ _t : ℝ, (Set.Ici (0:ℝ)).indicator (fun _ => c) _t) = ⊤ := by
    rw [lintegral_indicator_const measurableSet_Ici,Real.volume_Ici,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hi).ne']
  apply top_unique
  rw [← he]
  apply lintegral_mono
  intro t
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ici 0 from ht)]
    apply ENNReal.ofReal_le_ofReal
    rw [min_eq_left (one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ht),← P.total,lPrice,
      ← sum_sub_distrib]
    apply le_trans _ (single_le_sum (f := fun j => P.p j - min (P.p j) (2^t * Q.p j))
      (fun j _ => sub_nonneg.mpr (min_le_left _ _)) (mem_univ i))
    simp [k,min_eq_right hi.le]
  rw [Set.indicator_of_not_mem (show t ∉ Set.Ici 0 from ht)]
  exact bot_le

theorem KL_area (P Q : Law I) :
    (∫⁻ t : ℝ, ENNReal.ofReal (min 1 ((2:ℝ)^t) - lPrice P Q ((2:ℝ)^t))) =
      (D1 P Q).toENNReal := by
  by_cases h : singular P Q
  · rw [KL_infinite h,D1,if_pos h]
    simp
  obtain ⟨h₁,h₂⟩ := KL_integral h
  rw [← ofReal_integral_eq_lintegral_ofReal h₁ (Filter.Eventually.of_forall
    (fun t => gap_nn P Q _)),h₂,D1,if_neg h]
  simp

end Info.Agg
