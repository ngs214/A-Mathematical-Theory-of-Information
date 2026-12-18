import Information.OptimalOffset
import Information.Concentration
import Information.RankMoving

noncomputable section
open Filter Topology
namespace Info.Scale

def Tests (A : SeriesChan) (K R : ℝ) (T : Set ℝ) :=
  ∀ t ∈ T, Tendsto (curve A K t) atTop (𝓝 R)
def Orders (A : SeriesChan) (K R : ℝ) (T : Set ℝ) :=
  ∀ t ∈ T, Tendsto (fun n : ℕ => Chat (A n) (words K n) ((n:ℝ)/(n-t)) / n) atTop (𝓝 R)
variable {A : SeriesChan} {K t R : ℝ} {T : Set ℝ}

theorem curve_of_first (hr : 0 ≤ R) (hk : R < K) (ht : 0 < t)
    (h : FirstEquiv A (ref R)) : Tendsto (curve A K t) atTop (𝓝 R) := by
  obtain ⟨tx,sim⟩ := (reversible_rates A hr).mp h
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rcases lt_or_ge x 0 with hx'|hx'
    · exact Eventually.of_forall fun n => hx'.trans_le (Gamma_range _ _ _ _).1
    obtain ⟨r,h₁,h₂⟩ := exists_between hx
    exact curve_lower ht h₁ (th_tx (hx'.trans_lt h₁) (h₂.trans hk).le
      ((EReal.coe_lt_coe_iff.mpr h₂).trans_eq tx.symm))
  intro y hy
  obtain ⟨r,h₁,h₂⟩ := exists_between hy
  exact curve_upper (hr.trans_lt hk) ht h₂ (test_upper hr hk sim h₁)

theorem sim_of_tests (hr : 0 ≤ R) (hk : R < K) (hu : ∀ x : ℝ, ∃ t ∈ T, x < t)
    (h : Tests A K R T) : Csim A = (R:EReal) := by
  have hl := upper_end A (hr.trans_lt hk)
  have hc : clip K (Csim A) = R := by
    rcases lt_trichotomy (clip K (Csim A)) R with he|he|he
    · obtain ⟨b,hb⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds he))
      obtain ⟨t,ht,hbt⟩ := hu b
      exact False.elim ((hb t hbt.le).ne (h t ht).limsup_eq)
    · exact he
    obtain ⟨b,hb⟩ := eventually_atTop.mp (hl.eventually (lt_mem_nhds he))
    obtain ⟨t,ht,hbt⟩ := hu b
    exact False.elim ((hb t hbt.le).ne (h t ht).limsup_eq.symm)
  have hm := (clip_spec (hr.trans_lt hk) (csim_nonnegative A)).2.2
  rw [hc] at hm
  rcases le_total (Csim A) (K:EReal) with hh|hh
  · rwa [min_eq_right hh,eq_comm] at hm
  rw [min_eq_left hh] at hm
  exact False.elim ((EReal.coe_lt_coe_iff.mpr hk).ne hm)

theorem first_of_tests (hr : 0 ≤ R) (hk : R < K) (hp : ∀ t ∈ T, 0 < t)
    (hu : ∀ x : ℝ, ∃ t ∈ T, x < t) (h : Tests A K R T) : FirstEquiv A (ref R) := by
  have sim := sim_of_tests hr hk hu h
  apply (reversible_rates A hr).mpr
  refine ⟨le_antisymm ((rates_order A).trans sim.le) ?_,sim⟩
  by_contra! hh
  obtain ⟨r,h₁,h₂⟩ := EReal.exists_between_coe_real hh
  have h₃ := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (ctx_nonnegative A)).trans_lt h₁)
  have h₄ := EReal.coe_lt_coe_iff.mp h₂
  obtain ⟨t,ht,_⟩ := hu 0
  choose e he using fun n => (Gamma_max (A n) K t n).1
  have hl := near_left hr hk (hp t ht) e sim
    ((h t ht).congr (fun n => he n)) h₄
  have hq := (tendsto_const_nhds (x:=(1:ℝ))).sub hl
  simp only [sub_zero,sub_sub_cancel] at hq
  apply not_le_of_gt h₁
  apply tx_of_th h₃ (h₄.trans hk).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hq tendsto_const_nhds
    (fun n => (threshold_max (A n) K r n).2 (e n)) (fun n => (rankTail_unit A K r n).2)

theorem tests_iff_orders (A : SeriesChan) (R : ℝ) (T : Set ℝ) (hk : 0 ≤ K) :
    Tests A K R T ↔ Orders A K R T := by
  have gap (t : ℝ) : Tendsto (fun n : ℕ => curve A K t n -
      Chat (A n) (words K n) ((n:ℝ)/(n-t)) / n) atTop (𝓝 0) := by
    have hb := (eventually_gt_atTop (0:ℕ)).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop t))
    exact squeeze_zero' (hb.mono fun n hn => (Rank.moving (A n) K t hn.1 hn.2).1)
      (hb.mono fun n hn => (Rank.moving (A n) K t hn.1 hn.2).2) (Rank.moving_error hk)
  constructor
  · intro h t ht
    simpa only [sub_zero,sub_sub_cancel] using (h t ht).sub (gap t)
  intro h t ht
  simpa only [zero_add,sub_add_cancel] using (gap t).add (h t ht)

theorem criterion (A : SeriesChan) (hr : 0 ≤ R) (hk : R < K) (hp : ∀ t ∈ T, 0 < t)
    (hu : ∀ x : ℝ, ∃ t ∈ T, x < t) :
    (FirstEquiv A (ref R) ↔ Tests A K R T) ∧ (Tests A K R T ↔ Orders A K R T) ∧
    (Tests A K R T → ∀ t ∈ T, ∀ e : Codes A K, nearOptimal A K t e → codeConcentrates A K R e) := by
  refine ⟨⟨fun h t ht => curve_of_first hr hk (hp t ht) h,first_of_tests hr hk hp hu⟩,
    tests_iff_orders A R T (hr.trans hk.le),?_⟩
  intro h t ht e he
  apply encoder_concentration hr hk (hp t ht) e (sim_of_tests hr hk hu h)
  unfold nearOptimal at he
  simpa only [sub_zero,sub_sub_cancel] using (h t ht).sub he

theorem first_of_moving (hr : 0 ≤ R) (hk : R < K)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => Chat (A n) (words K n)
      ((n:ℝ)/(n-t)) / n) atTop (𝓝 R)) : FirstEquiv A (ref R) :=
  first_of_tests (T:=Set.Ioi 0) hr hk (fun _ ht => ht) (fun x =>
    ⟨max 0 x + 1,lt_add_of_le_of_pos (le_max_left (0:ℝ) x) one_pos,
      lt_add_of_le_of_pos (le_max_right _ _) one_pos⟩)
    ((tests_iff_orders A _ _ (hr.trans hk.le)).mpr h)
end Info.Scale
