import Information.ScaleMemoryless
import Information.Concentration

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale

variable {m : ℕ → ℕ+} {R : ℝ} {A : SeriesChan}

def Below (m : ℕ → ℕ+) (R : ℝ) :=
  limsup (fun n => (rate m n:EReal)) atTop < (R:EReal)
def Above (m : ℕ → ℕ+) (R : ℝ) :=
  (R:EReal) < liminf (fun n => (rate m n:EReal)) atTop

theorem smaller_labels (h : Below m R) :
    ∃ r, 0 ≤ r ∧ r < R ∧ ∀ᶠ n in atTop, m n ≤ labels r n := by
  obtain ⟨u,hu,h'⟩ := EReal.exists_between_coe_real h
  obtain ⟨r,h1,h2⟩ := exists_between (EReal.coe_lt_coe_iff.mp h')
  have he := (eventually_lt_of_limsup_lt hu).mono fun n hn => EReal.coe_lt_coe_iff.mp hn
  obtain ⟨n,hn⟩ := he.exists
  have hr := (div_nonneg (bits_nonneg (m n)) (Nat.cast_nonneg n)).trans (hn.trans h1).le
  refine ⟨r,hr,h2,?_⟩
  filter_upwards [eventually_gt_atTop 0,he,(rate_labels hr).eventually (lt_mem_nhds h1)]
    with i hi hi1 hi2
  exact (rate_le hi).mp (hi1.trans hi2).le

theorem larger_labels (h : Above m R) (hr : 0 ≤ R) :
    ∃ r, R < r ∧ ∀ᶠ n in atTop, labels r n ≤ m n := by
  obtain ⟨u,h',hu⟩ := EReal.exists_between_coe_real h
  obtain ⟨r,h1,h2⟩ := exists_between (EReal.coe_lt_coe_iff.mp h')
  refine ⟨r,h1,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_lt_of_lt_liminf hu,
    (rate_labels (hr.trans h1.le)).eventually (gt_mem_nhds h2)] with i hi hi1 hi2
  exact (rate_le hi).mp (lt_trans hi2 (EReal.coe_lt_coe_iff.mp hi1)).le

theorem sim_fail (h : Below m R) (hA : FirstEquiv A (ref R)) (hr : 0 ≤ R) :
    Tendsto (fun n => simErr (A n) (m n)) atTop (𝓝 1) := by
  obtain ⟨u,hu,h',he⟩ := smaller_labels h
  obtain ⟨v,hv,hv'⟩ := exists_between h'
  have ht := tx_of_first hA.1 hr v (hu.trans hv.le) hv'
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht).sub
    (ratio_zero (rate_labels hu) (rate_labels (hu.trans hv.le)) hv)
  rw [sub_zero,sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds _
    (Eventually.of_forall fun n => (simErr_unit _ _).2)
  filter_upwards [he] with n hn
  rw [err,pm_loss,sub_sub_cancel]
  exact (code_lower _ _ _).trans (err_anti ((J_ord _ _).mpr hn) _)

theorem strict_rates (hr : 0 ≤ R) (hA : FirstEquiv A (ref R)) (m : ℕ → ℕ+) :
    (Below m R → tx A m ∧ Tendsto (fun n => simErr (A n) (m n)) atTop (𝓝 1)) ∧
    (Above m R → Tendsto (fun n => pm (A n) (m n)) atTop (𝓝 0) ∧ simulate A m) := by
  constructor
  · intro h
    obtain ⟨r,hr',hlt,he⟩ := smaller_labels h
    refine ⟨?_,sim_fail h hA hr⟩
    exact squeeze_zero' (Eventually.of_forall fun n => err_nn _ _)
      (he.mono fun n hn => err_mono ((J_ord _ _).mpr hn) _)
      (tx_of_first hA.1 hr r hr' hlt)
  · intro h
    obtain ⟨r,hlt,he⟩ := larger_labels h hr
    have hs := ((sharp_iff hr).mp hA).2 r hlt
    have hb := squeeze_zero' (f:=fun n => pm (A n) (m n))
      (Eventually.of_forall fun n => (pm_unit _ _).1)
      (he.mono fun n hn => pm_antitone _ hn) hs
    refine ⟨hb,squeeze_zero (fun n => err_nn _ _) (fun n => ?_) hb⟩
    exact (code_upper_even _ _).trans (pm_antitone _ (by
      change (m n).val ≤ 2*(m n).val
      omega))

theorem strict_code (hr : 0 ≤ R) (hA : FirstEquiv A (ref R)) (h : Above m R)
    (e : ∀ n, Fin (m n) → (A n).X) (d : ∀ n, (A n).Y → Fin (m n)) :
    Tendsto (fun n => hit (A n) (m n) (e n) (d n)) atTop (𝓝 0) :=
  squeeze_zero (fun n => div_nonneg (sum_nonneg fun _ _ => Law.nonneg _ _) (Nat.cast_nonneg _))
    (fun n => (pm_best _ _).2 (e n) (d n)) (((strict_rates hr hA m).2 h).1)

theorem good_codes (hr : 0 ≤ R) (hA : FirstEquiv A (ref R)) (h : Below m R) :
    ∃ (e : ∀ n, Fin (m n) → (A n).X) (d : ∀ n, (A n).Y → Fin (m n)),
      Tendsto (fun n => 1 - hit (A n) (m n) (e n) (d n)) atTop (𝓝 0) := by
  choose e d he using fun n => (pm_best (A n) (m n)).1
  refine ⟨e,d,?_⟩
  simpa only [tx,err,pm_loss,he] using (((strict_rates hr hA m).1 h).1)

theorem shannon (W : Chan) :
    IsGreatest (Set.range (mutualInfo W)) (capacity W) ∧
    Ctx (iid W) = (capacity W:EReal) ∧ Csim (iid W) = (capacity W:EReal) ∧
    ∀ m, (Below m (capacity W) → tx (iid W) m ∧
      Tendsto (fun n => simErr (iid W n) (m n)) atTop (𝓝 1)) ∧
      (Above m (capacity W) → Tendsto (fun n => pm (iid W n) (m n)) atTop (𝓝 0) ∧
        simulate (iid W) m) := by
  have hf := iid_first W
  obtain ⟨ht,hs⟩ := (reversible_rates _ (capacity_nn W)).mp hf
  exact ⟨capacity_max W,ht,hs,strict_rates (capacity_nn W) hf⟩

theorem capacity_order (W V : Chan) :
    First (iid W) (iid V) ↔ capacity V ≤ capacity W := by
  obtain ⟨hw,hw'⟩ := iid_first W
  obtain ⟨hv,hv'⟩ := iid_first V
  rw [← ref_order (capacity_nn W) (capacity_nn V)]
  exact ⟨fun h => hw'.trans (h.trans hv),fun h => hw.trans (h.trans hv')⟩
end Info.Scale
