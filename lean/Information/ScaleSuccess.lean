import Information.ScaleBounded

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
variable {A : SeriesChan} {r : ℝ} {m : ℕ → ℕ+}

def supThreshold (P : ℝ → Prop) := ⨆ r : {r : ℝ // 0 ≤ r ∧ P r}, (r.val:EReal)
def infThreshold (P : ℝ → Prop) := ⨅ r : {r : ℝ // 0 ≤ r ∧ P r}, (r.val:EReal)

theorem sup_formula (P : ℝ → Prop) (h0 : P 0)
    (h : ∀ r : ℝ, 0 < r → (r:EReal) < Ctx A → P r)
    (k : ∀ r : ℝ, 0 ≤ r → P r → (r:EReal) ≤ Ctx A) :
    Ctx A = supThreshold P := by
  apply le_antisymm
  · by_contra! he
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real he
    have hb (u : ℝ) (hu : 0 ≤ u) (hp : P u) : (u:EReal) ≤ supThreshold P :=
      le_iSup (fun x : {x : ℝ // 0 ≤ x ∧ P x} => (x.val:EReal)) ⟨u,hu,hp⟩
    have h1 := EReal.coe_lt_coe_iff.mp ((hb 0 le_rfl h0).trans_lt hr)
    exact not_le_of_gt hr (hb r h1.le (h r h1 hr'))
  exact iSup_le fun x => k _ x.property.1 x.property.2

theorem inf_formula (P : ℝ → Prop)
    (h : ∀ r : ℝ, 0 < r → Csim A < (r:EReal) → P r)
    (k : ∀ r : ℝ, 0 ≤ r → P r → Csim A ≤ (r:EReal)) :
    Csim A = infThreshold P := by
  apply le_antisymm (le_iInf fun x => k _ x.property.1 x.property.2)
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real he
  have h1 := EReal.coe_lt_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans_lt hr)
  exact not_le_of_gt hr' (iInf_le (fun x : {x : ℝ // 0 ≤ x ∧ P x} => (x.val:EReal))
    ⟨r,h1.le,h r h1 hr⟩)

theorem pm_to_one : Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 1) ↔ tx A m := by
  simp only [tx,err,pm_loss]
  exact ⟨fun h => by simpa using h.const_sub 1,fun h => by simpa using h.const_sub 1⟩

theorem success_tx (hr : 0 ≤ r) (hm : Tendsto (rate m) atTop (𝓝 r))
    (hc : (r:EReal) < Ctx A) : Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 1) := by
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real hc
  have hlt := EReal.coe_lt_coe_iff.mp hs
  have hs0 := hr.trans hlt.le
  apply pm_to_one.mpr
  exact squeeze_zero' (Eventually.of_forall fun n => err_nn _ _)
    ((rate_eventually hm (words_rate hs0) hlt).mono fun n hn => err_mono ((J_ord _ _).mpr hn) _)
    (tx_words hs0 hs')

theorem success_sim (hm : Tendsto (rate m) atTop (𝓝 r))
    (hc : Csim A < (r:EReal)) : Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 0) := by
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real hc
  have hs0 := EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans hs.le)
  have h1 := (show Tendsto _ _ _ from sim_labels hs).add
    (ratio_zero (rate_labels hs0) hm (EReal.coe_lt_coe_iff.mp hs'))
  rw [zero_add] at h1
  exact squeeze_zero (fun n => (pm_unit _ _).1)
    (fun n => sub_le_iff_le_add.mp (code_lower _ _ _)) h1

theorem tx_from_success (hm : Tendsto (rate m) atTop (𝓝 r))
    (h : Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 1)) : (r:EReal) ≤ Ctx A :=
  tx_cut.mp fun s hs => ⟨m,pm_to_one.mp h,hm.eventually (le_mem_nhds hs)⟩

theorem sim_from_success (hm : Tendsto (rate m) atTop (𝓝 r))
    (h : Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 0)) : Csim A ≤ (r:EReal) :=
  sim_cut.mp fun s hs => ⟨m,squeeze_zero (fun n => err_nn _ _) (fun n =>
    (code_upper_even _ _).trans (pm_antitone _ (by change (m n).val ≤ 2*(m n).val;omega))) h,
    hm.eventually (ge_mem_nhds hs)⟩

def ceilWords (r : ℝ) (n : ℕ) : ℕ+ := ⟨⌈(2:ℝ)^((n:ℝ)*r)⌉₊,Nat.ceil_pos.mpr (by positivity)⟩

theorem ceil_rate (hr : 0 ≤ r) : Tendsto (rate (ceilWords r)) atTop (𝓝 r) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate_labels hr) (words_rate hr)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (rate_le hn).mpr
    apply (Nat.cast_le (α:=ℝ)).mp
    change ((2^⌊(n:ℝ)*r⌋₊ : ℕ):ℝ) ≤ _
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le one_le_two
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr))).trans (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (rate_le hn).mpr
    change ⌈(2:ℝ)^((n:ℝ)*r)⌉₊ ≤ 2^⌈(n:ℝ)*r⌉₊
    rw [Nat.ceil_le,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)

theorem success_rates (A : SeriesChan) :
    Ctx A = supThreshold (fun r => Tendsto (fun n => pm (A n) (ceilWords r n)) atTop (𝓝 1)) ∧
    Csim A = infThreshold (fun r => Tendsto (fun n => pm (A n) (ceilWords r n)) atTop (𝓝 0)) := by
  refine ⟨sup_formula _ ?_ (fun r hr => success_tx hr.le (ceil_rate hr.le))
    (fun r hr => tx_from_success (ceil_rate hr)),
    inf_formula _ (fun r hr => success_sim (ceil_rate hr.le))
    (fun r hr => sim_from_success (ceil_rate hr))⟩
  have he (n : ℕ) : ceilWords 0 n = 1 := by apply PNat.eq; simp [ceilWords]
  simp [he,pm_one]

def lowTail (A : SeriesChan) (r : ℝ) (n : ℕ) :=
  prob (A n) {k | (k:ℝ)/n < r}
def highTail (A : SeriesChan) (r : ℝ) (n : ℕ) :=
  prob (A n) {k | r < (k:ℝ)/n}

theorem law_lower (A : SeriesChan) (r : ℝ) :
    Tendsto (lowTail A r) atTop (𝓝 0) ↔ Tendsto (fun n => pm (A n) (words r n)) atTop (𝓝 1) := by
  rw [pm_to_one,tx]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [lowTail,words,← law_below]
  congr 1
  ext k
  simp [div_lt_iff₀ ((Nat.cast_pos (α:=ℝ)).mpr hn),mul_comm r,Nat.lt_ceil]

def upperWords (r : ℝ) (n : ℕ) := powTwo (⌊(n:ℝ)*r⌋₊+1)
theorem upper_words_rate (hr : 0 ≤ r) : Tendsto (rate (upperWords r)) atTop (𝓝 r) := by
  have hl := (rate_labels hr).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hl
  apply hl.congr
  intro n
  rw [rate_floor,rate,upperWords,powTwo_bits,Nat.cast_add,Nat.cast_one,add_div]

theorem law_upper (A : SeriesChan) (hr : 0 ≤ r) :
    Tendsto (highTail A r) atTop (𝓝 0) ↔
    Tendsto (fun n => pm (A n) (upperWords r n)) atTop (𝓝 0) := by
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [highTail,upperWords,← law_tail]
  congr 1
  ext k
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,lt_div_iff₀ (Nat.cast_pos.mpr hn),
    mul_comm r,← Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hr)]
  rfl

theorem law_rates (A : SeriesChan) :
    Ctx A = supThreshold (fun v => Tendsto (lowTail A v) atTop (𝓝 0)) ∧
    Csim A = infThreshold (fun v => Tendsto (highTail A v) atTop (𝓝 0)) := by
  refine ⟨sup_formula _ ?_
    (fun r hr h => (law_lower A r).mpr (success_tx hr.le (words_rate hr.le) h))
    (fun r hr h => tx_from_success (words_rate hr) ((law_lower A r).mp h)),
    inf_formula _ (fun r hr h => (law_upper A hr.le).mpr (success_sim (upper_words_rate hr.le) h))
      (fun r hr h => sim_from_success (upper_words_rate hr) ((law_upper A hr).mp h))⟩
  rw [law_lower]
  have he (n : ℕ) : words 0 n = 1 := by apply PNat.eq; simp [words,powTwo]
  simp [he,pm_one]

end Info.Scale
