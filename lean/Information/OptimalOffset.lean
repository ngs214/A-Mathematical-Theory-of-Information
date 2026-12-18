import Information.Ends

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale
variable {A : SeriesChan} {K r s t R : ℝ}

def Codes (A : SeriesChan) (K : ℝ) := ∀ n, Fin (words K n) → (A n).X
def nearOptimal (A : SeriesChan) (K t : ℝ) (e : Codes A K) :=
  Tendsto (fun n => curve A K t n - objective (A n) n (e n) t) atTop (𝓝 0)
def codeConcentrates (A : SeriesChan) (K R : ℝ) (e : Codes A K) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (codeLaw (A n) (e n)).mass
    (univ.filter fun a => ε ≤ |Z (A n) n (e n) a.1 a.2 - R|)) atTop (𝓝 0)

theorem split_moment (A : Chan) (n : ℕ) (ht : 0 < t) (e : Fin (words K n) → A.X)
    (h : r < s) :
    moment A n e t + (2^(t*s)-2^(t*r))*(1-atRate A n e r) ≤
      (2:ℝ)^(t*s) + 2^(t*Kround K n)*threshold A K s n := by
  let c : ℝ := 2^(t*s)-2^(t*r)
  let b : ℝ := 2^(t*Kround K n)
  let q := codeLaw A e
  let F (x : Fin (words K n) × A.Y) := Z A n e x.1 x.2
  let ind (u : ℝ) (x : Fin (words K n) × A.Y) : ℝ := if u ≤ F x then 1 else 0
  have ht' : 0 < c := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (mul_lt_mul_of_pos_left h ht))
  have hs : 0 ≤ b := by unfold b;positivity
  have h1 (x : Fin (words K n) × A.Y) :
      (2:ℝ)^(t*F x) + c*(1-ind r x) ≤ 2^(t*s) + b*ind s x := by
    by_cases h₂ : s ≤ F x
    · have hu : (2:ℝ)^(t*F x) ≤ b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Z_bound A K n e x.1 x.2).2 ht.le)
      simp only [ind, if_pos h₂,if_pos (h.le.trans h₂),sub_self,mul_zero,add_zero,mul_one]
      exact le_add_of_nonneg_of_le (by positivity) hu
    · have h₃ := le_of_not_ge h₂
      by_cases h₄ : r ≤ F x
      · simp only [ind,if_pos h₄,if_neg h₂,mul_zero,sub_self,add_zero]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h₃ ht.le)
      · simp only [ind,if_neg h₄,if_neg h₂,mul_zero,sub_zero,mul_one,add_zero,c]
        linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (mul_le_mul_of_nonneg_left (le_of_not_ge h₄) ht.le)]
  have hb := avg_mono q (fun x _ => h1 x)
  rw [avg_linear] at hb
  apply le_trans _ (add_le_add (le_refl ((2:ℝ)^(t*s))) (mul_le_mul_of_nonneg_left
    ((threshold_max A K s n).2 e) hs))
  rw [rate_avg,rate_avg]
  apply le_trans _ hb
  have he : avg q (fun x => (2:ℝ)^(t*F x) + c*(1-ind r x)) =
      moment A n e t + c*(1-avg q (ind r)) := by
    have hh : avg q (fun x => c*(1-ind r x)) = c*(1-avg q (ind r)) := by
      simp only [mul_sub,mul_one]
      simp only [sub_eq_add_neg,← neg_mul]
      exact avg_linear q (ind r) c (-c)
    rw [← hh]
    simp only [avg,mul_add,sum_add_distrib,moment,q,F]
  exact he.ge

theorem test_upper (hr : 0 ≤ R) (hk : R < K) (sim : Csim A = (R:EReal))
    (h : R < s) :
    Tendsto (rankTail A K s) atTop (𝓝 0) := by
  rcases le_or_gt s K with hK|hK
  · exact th_sim (hr.trans_lt h) hK (sim.trans_lt (EReal.coe_lt_coe_iff.mpr h))
  have hl := (Kround_limit (hr.trans hk.le)).eventually (gt_mem_nhds hK)
  apply tendsto_const_nhds.congr'
  filter_upwards [hl] with n hn
  obtain ⟨e,he⟩ := (threshold_max (A n) K s n).1
  have he' (i y) : ¬s ≤ Z (A n) n e i y :=
    not_le_of_gt (((Z_bound (A n) K n e i y).2).trans_lt hn)
  rw [rankTail,he]
  simp [atRate,Law.mass,he']

theorem near_left (hr : 0 ≤ R) (hk : R < K) (ht : 0 < t) (e : Codes A K)
    (sim : Csim A = (R:EReal)) (he : Tendsto (fun n => objective (A n) n (e n) t) atTop (𝓝 R))
    (h : r < R) : Tendsto (fun n => 1-atRate (A n) n (e n) r) atTop (𝓝 0) := by
  have htend : Tendsto (fun n => moment (A n) n (e n) t) atTop (𝓝 ((2:ℝ)^(t*R))) := by
    simpa only [fun n => moment_eq (A n) n (e n) ht.ne'] using exp2_lim (he.const_mul t)
  have nn (n : ℕ) : 0 ≤ 1-atRate (A n) n (e n) r := sub_nonneg.mpr
    (((threshold_max _ K _ _).2 _).trans (rankTail_unit A K r n).2)
  by_contra ha
  obtain ⟨δ,hδ,hf⟩ := small_pos nn ha
  have bound (s : ℝ) (hs : R < s) :
      (2:ℝ)^(t*R) + (2^(t*s)-2^(t*r))*δ ≤ 2^(t*s) := by
    have hq := (exp2_lim ((Kround_limit (hr.trans hk.le)).const_mul t)).mul
      (test_upper hr hk sim hs)
    have hq' := hq.const_add ((2:ℝ)^(t*s))
    rw [mul_zero,add_zero] at hq'
    by_contra! hh
    obtain ⟨n,hf',hne⟩ := (hf.and_eventually
      (hq'.eventually_lt (htend.add_const (((2:ℝ)^(t*s)-2^(t*r))*δ)) hh)).exists
    have hp : 0 ≤ (2:ℝ)^(t*s)-2^(t*r) := sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (mul_le_mul_of_nonneg_left (h.trans hs).le ht.le))
    exact not_lt_of_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hf' hp)).trans
      (split_moment _ _ ht (e n) (h.trans hs))) hne
  have hp : 0 < (2:ℝ)^(t*R)-2^(t*r) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_left h ht))
  have he' : Tendsto (fun s : ℝ => (2:ℝ)^(t*s)) (𝓝[>] R) (𝓝 ((2:ℝ)^(t*R))) := by
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have hl : Tendsto (fun s : ℝ => s) (𝓝[>] R) (𝓝 R) := nhdsWithin_le_nhds
    exact ((hl.const_mul t).const_mul _).rexp
  have hlim := le_of_tendsto_of_tendsto
    (((he'.sub_const ((2:ℝ)^(t*r))).mul_const δ).const_add ((2:ℝ)^(t*R))) he'
    (by filter_upwards [self_mem_nhdsWithin] with x hx using bound x hx)
  linarith [mul_pos hp hδ]

theorem encoder_concentration (hr : 0 ≤ R) (hk : R < K) (ht : 0 < t) (e : Codes A K)
    (sim : Csim A = (R:EReal)) (he : Tendsto (fun n => objective (A n) n (e n) t) atTop (𝓝 R)) :
    codeConcentrates A K R e := by
  intro ε hε
  have hu := (near_left hr hk ht e sim he (sub_lt_self R (half_pos hε))).add
    (test_upper hr hk sim (lt_add_of_pos_right R hε))
  rw [zero_add] at hu
  refine squeeze_zero (fun n => sum_nonneg fun _ _ => Law.nonneg _ _) (fun n => ?_) hu
  apply le_trans _ (add_le_add le_rfl ((threshold_max (A n) K (R+ε) n).2 (e n)))
  rw [rate_avg,rate_avg,Law.mass,sum_filter]
  let q := codeLaw (A n) (e n)
  conv_rhs => lhs; lhs; rw [← q.total]
  simp only [avg,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hx := q.nonneg x
  change 0 ≤ (codeLaw _ _).p x at hx
  simp only [le_abs,q]
  split_ifs <;> (try cases ‹ε ≤ _ ∨ ε ≤ _›) <;> linarith
end Info.Scale
