import Information.Offset

noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale

def clip (K : ℝ) (r : EReal) := (min (K:EReal) r).toReal
variable {A : SeriesChan} {K s r t : ℝ} {c : EReal}

theorem clip_spec (hk : 0 < K) (hc : 0 ≤ c) :
    0 ≤ clip K c ∧ clip K c ≤ K ∧ (clip K c : EReal) = min (K:EReal) c := by
  have h := le_min (EReal.coe_zero.ge.trans (EReal.coe_le_coe_iff.mpr hk.le)) hc
  have ht : min (K:EReal) c ≠ ⊤ := (lt_of_le_of_lt (min_le_left _ _) (EReal.coe_lt_top K)).ne
  have he := EReal.coe_toReal ht (ne_bot_of_le_ne_bot EReal.zero_ne_bot h)
  exact ⟨EReal.toReal_nonneg h,EReal.coe_le_coe_iff.mp (he.le.trans (min_le_left _ _)),he⟩

theorem clip_lt (hk : 0 < K) (hc : 0 ≤ c) (h : s < clip K c) : (s:EReal) < c :=
  (EReal.coe_lt_coe_iff.mpr h).trans_le ((clip_spec hk hc).2.2.le.trans (min_le_right _ _))

theorem lt_clip (hk : 0 < K) (hc : 0 ≤ c) (h : clip K c < s) (hs : s ≤ K) :
    c < (s:EReal) := by
  by_contra! he
  exact not_le_of_gt h (EReal.coe_le_coe_iff.mp
    ((le_min (EReal.coe_le_coe_iff.mpr hs) he).trans (clip_spec hk hc).2.2.ge))

theorem gamma_lims (A : SeriesChan) (hk : 0 < K) (t : ℝ) :
    0 ≤ liminf (curve A K t) atTop ∧
    liminf (curve A K t) atTop ≤ limsup (curve A K t) atTop ∧
    limsup (curve A K t) atTop ≤ K := by
  obtain ⟨hl,hu⟩ := bounded_curve A t hk
  refine ⟨le_liminf_of_le hu.isCoboundedUnder_ge
    (Eventually.of_forall fun n => (Gamma_range _ _ _ _).1),liminf_le_limsup hu hl,?_⟩
  exact (limsup_le_limsup (v := Kround K) (Eventually.of_forall fun n =>
    (Gamma_range _ _ _ _).2) hl.isCoboundedUnder_le
    (Kround_limit hk.le).isBoundedUnder_le).trans_eq (Kround_limit hk.le).limsup_eq

theorem upper_sim (A : SeriesChan) (hk : 0 < K) (ht : 0 < t) :
    limsup (curve A K t) atTop ≤ clip K (Csim A) := by
  obtain ⟨hl,hu⟩ := bounded_curve A t hk
  apply (limsup_le_iff hl.isCoboundedUnder_le hu).mpr
  intro v hv
  rcases lt_or_ge K v with he|he
  · filter_upwards [(Kround_limit hk.le).eventually (gt_mem_nhds he)] with n hn
    exact ((Gamma_range _ _ _ _).2).trans_lt hn
  obtain ⟨x,hx,hv'⟩ := exists_between hv
  have hs := (clip_spec hk (csim_nonnegative A)).1.trans_lt hx
  exact curve_upper hk ht hv' (th_sim hs (hv'.le.trans he)
    (lt_clip hk (csim_nonnegative A) hx (hv'.le.trans he)))

theorem lower_tx (A : SeriesChan) (hk : 0 < K) (ht : 0 < t) :
    clip K (Ctx A) ≤ liminf (curve A K (-t)) atTop := by
  obtain ⟨hl,hu⟩ := bounded_curve A (-t) hk
  apply (le_liminf_iff hu.isCoboundedUnder_ge hl).mpr
  intro v hv
  rcases lt_or_ge v 0 with he|he
  · exact Eventually.of_forall fun n => he.trans_le (Gamma_range _ _ _ _).1
  obtain ⟨x,hx,hv'⟩ := exists_between hv
  exact negative_lower ht hx (th_tx (he.trans_lt hx)
    (hv'.le.trans (clip_spec hk (ctx_nonnegative A)).2.1)
    (clip_lt hk (ctx_nonnegative A) hv'))

theorem small_pos {f : ℕ → ℝ} (hn : ∀ n, 0 ≤ f n) (h : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ f n := by
  by_contra! hh
  apply h
  rw [Metric.tendsto_nhds]
  intro ε he
  have hx : ¬ ∃ᶠ n in atTop, ε ≤ f n := by simpa using hh ε he
  filter_upwards [not_frequently.mp hx] with n hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn _)]
  exact lt_of_not_ge hn'

theorem upper_end (A : SeriesChan) (hk : 0 < K) :
    Tendsto (fun t : ℝ => limsup (curve A K t) atTop) atTop (𝓝 (clip K (Csim A))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hb0|hb0
    · exact Eventually.of_forall fun t =>
        hb0.trans_le ((gamma_lims A hk t).1.trans (gamma_lims A hk t).2.1)
    obtain ⟨r,hbr,hr⟩ := exists_between hb
    obtain ⟨s,hbs,hs⟩ := exists_between hbr
    have hrK := hr.le.trans (clip_spec hk (csim_nonnegative A)).2.1
    have hn : ¬ Tendsto (rankTail A K r) atTop (𝓝 0) := fun h =>
      not_le_of_gt (clip_lt hk (csim_nonnegative A) hr) (sim_of_th (hb0.trans_lt hbr) hrK h)
    obtain ⟨ε,hε,hf⟩ := small_pos (fun n => (rankTail_unit A K r n).1) hn
    filter_upwards [eventually_gt_atTop (0:ℝ),(offset_decay hs).eventually
      (gt_mem_nhds hε)] with t ht he
    by_contra! hh
    have hv := eventually_lt_of_limsup_lt (hh.trans_lt hbs) (bounded_curve A t hk).2
    obtain ⟨n,h₁,h₂⟩ := (hf.and_eventually (rankTail_small (r:=r) ht hv)).exists
    exact not_le_of_gt he (h₁.trans h₂)
  · intro b hb
    exact (eventually_gt_atTop (0:ℝ)).mono fun t ht => (upper_sim A hk ht).trans_lt hb

theorem lower_end (A : SeriesChan) (hk : 0 < K) :
    Tendsto (fun t : ℝ => liminf (curve A K (-t)) atTop) atTop (𝓝 (clip K (Ctx A))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact (eventually_gt_atTop (0:ℝ)).mono fun t ht => hb.trans_le (lower_tx A hk ht)
  · intro b hb
    rcases lt_or_ge K b with hK|hK
    · exact Eventually.of_forall fun t => ((gamma_lims A hk (-t)).2.1.trans
        (gamma_lims A hk (-t)).2.2).trans_lt hK
    obtain ⟨r,hr,hrb⟩ := exists_between hb
    obtain ⟨s,hs,hsb⟩ := exists_between hrb
    have h0 := (clip_spec hk (ctx_nonnegative A)).1.trans_lt hr
    have hn : ¬ Tendsto (fun n => 1-rankTail A K r n) atTop (𝓝 0) := by
      intro h
      have he : Tendsto (rankTail A K r) atTop (𝓝 1) := by
        simpa using h.const_sub 1
      exact not_le_of_gt (lt_clip hk (ctx_nonnegative A) hr (hrb.le.trans hK))
        (tx_of_th h0 (hrb.le.trans hK) he)
    obtain ⟨ε,hε,hf⟩ := small_pos (fun n => sub_nonneg.mpr (rankTail_unit A K r n).2) hn
    filter_upwards [eventually_gt_atTop (0:ℝ),(offset_decay hs).eventually (gt_mem_nhds hε)]
      with t ht he
    by_contra! hh
    have hv := eventually_lt_of_lt_liminf (hsb.trans_le hh) (bounded_curve A (-t) hk).1
    obtain ⟨n,h₁,h₂⟩ := (hf.and_eventually (missing_small (r:=r) ht hv)).exists
    exact not_le_of_gt he (h₁.trans h₂)
end Info.Scale
