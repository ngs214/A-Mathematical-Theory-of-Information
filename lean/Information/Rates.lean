import Information.RateCuts
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale

def Ctx (A : SeriesChan) : EReal :=
  ⨆ m : {m // tx A m}, liminf (fun n => (rate m.val n : EReal)) atTop
def Csim (A : SeriesChan) : EReal :=
  ⨅ m : {m // simulate A m}, limsup (fun n => (rate m.val n : EReal)) atTop

variable {A : SeriesChan} {R : ℝ}
theorem tx_cut : txCut A R ↔ (R : EReal) ≤ Ctx A := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨u,hu,hr⟩ := EReal.exists_between_coe_real he
    obtain ⟨m,hm,hl⟩ := h u (EReal.coe_lt_coe_iff.mp hr)
    have hh : (u : EReal) ≤ liminf (fun n => (rate m n : EReal)) atTop :=
      le_liminf_of_le (h := hl.mono fun n hn => EReal.coe_le_coe_iff.mpr hn)
    exact not_le_of_gt hu (hh.trans (le_iSup (fun m : {m // tx A m} =>
      liminf (fun n => (rate m.val n : EReal)) atTop) ⟨m,hm⟩))
  · intro h u hu
    obtain ⟨m,hm⟩ := lt_iSup_iff.mp ((EReal.coe_lt_coe_iff.mpr hu).trans_le h)
    exact ⟨m.val,m.property,(eventually_lt_of_lt_liminf hm).mono fun n hn =>
      EReal.coe_le_coe_iff.mp hn.le⟩

theorem sim_cut : simCut A R ↔ Csim A ≤ (R : EReal) := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨u,hr,hu⟩ := EReal.exists_between_coe_real he
    obtain ⟨m,hm,hl⟩ := h u (EReal.coe_lt_coe_iff.mp hr)
    have hh : limsup (fun n => (rate m n : EReal)) atTop ≤ (u : EReal) :=
      limsup_le_of_le (h := hl.mono fun n hn => EReal.coe_le_coe_iff.mpr hn)
    exact not_le_of_gt hu ((iInf_le (fun m : {m // simulate A m} =>
      limsup (fun n => (rate m.val n : EReal)) atTop) ⟨m,hm⟩).trans hh)
  · intro h u hu
    obtain ⟨m,hm⟩ := iInf_lt_iff.mp (h.trans_lt (EReal.coe_lt_coe_iff.mpr hu))
    exact ⟨m.val,m.property,(eventually_lt_of_limsup_lt hm).mono fun n hn =>
      EReal.coe_le_coe_iff.mp hn.le⟩

theorem rate_references (A : SeriesChan) (hr : 0 ≤ R) :
    (First A (ref R) ↔ (R : EReal) ≤ Ctx A) ∧
    (First (ref R) A ↔ Csim A ≤ (R : EReal)) :=
  ⟨(first_tx hr).trans tx_cut,(first_sim hr).trans sim_cut⟩

theorem ref_order {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    First (ref r) (ref s) ↔ s ≤ r := by
  constructor
  · intro h
    by_contra! hl
    obtain ⟨u,hu,hv⟩ := exists_between hl
    have hpos := hr.trans hu.le
    have ht := tx_of_first h hs u hpos hv
    have hlm := ratio_zero (rate_labels hr) (rate_labels hpos) hu
    have he : Tendsto (fun n => err (ref r n) (J (labels u n)) +
        ((labels r n).val:ℝ)/(labels u n).val) atTop (𝓝 0) := by
      simpa only [zero_add] using Tendsto.add ht hlm
    obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
    have hc := pm_count (J (labels r n)) (labels u n)
    change _ ≤ (Fintype.card (Fin (labels r n)):ℝ) / _ at hc
    rw [Fintype.card_fin] at hc
    change err (J (labels r n)) (J (labels u n)) + _ < _ at hn
    rw [err,pm_loss] at hn
    linarith
  · intro h
    apply first_of_le
    intro n
    apply (J_ord _ _).mpr
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))

theorem ctx_nonnegative (A : SeriesChan) : 0 ≤ Ctx A := by
  rw [← EReal.coe_zero,← (rate_references A le_rfl).1]
  apply first_of_le
  intro n
  simp only [ref,mul_zero,Nat.floor_zero]
  exact (lower_iff _ _).mpr (a (A n)).pos

theorem csim_nonnegative (A : SeriesChan) : 0 ≤ Csim A := by
  apply le_iInf
  intro m
  apply le_trans _ (liminf_le_limsup (u := fun n => (rate m.val n : EReal)) (f := atTop))
  refine le_liminf_of_le (h := ?_)
  refine Eventually.of_forall fun n => ?_
  ·
    rw [← EReal.coe_zero,EReal.coe_le_coe_iff]
    exact div_nonneg (bits_nonneg _) (Nat.cast_nonneg _)

theorem rates_order (A : SeriesChan) : Ctx A ≤ Csim A := by
  by_contra! he
  obtain ⟨r,hr,hu⟩ := EReal.exists_between_coe_real he
  obtain ⟨s,hs,ht⟩ := EReal.exists_between_coe_real hu
  have r0 := EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (csim_nonnegative A)).trans hr.le)
  have s0 := r0.trans (EReal.coe_le_coe_iff.mp hs.le)
  have h := ((rate_references A r0).2.mpr hr.le).trans ((rate_references A s0).1.mpr ht.le)
  exact not_le_of_gt (EReal.coe_lt_coe_iff.mp hs) ((ref_order r0 s0).mp h)

theorem reversible_rates (A : SeriesChan) (hr : 0 ≤ R) :
    FirstEquiv A (ref R) ↔ Ctx A = (R:EReal) ∧ Csim A = (R:EReal) := by
  rw [FirstEquiv,(rate_references A hr).1,(rate_references A hr).2]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨le_antisymm ((rates_order A).trans hu) hl,le_antisymm hu (hl.trans (rates_order A))⟩
  · rintro ⟨h,k⟩
    exact ⟨h.ge,k.le⟩
end Info.Scale
