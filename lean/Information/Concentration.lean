import Information.Rates
import Information.ScaleWindow
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale

theorem prob_mono (A : Chan) {s t : Set ℕ} (h : s ⊆ t) : prob A s ≤ prob A t := by
  have hp (u : Set ℕ) : Summable (fun i => if i ∈ u then mass A i else 0) :=
    Summable.of_nonneg_of_le (fun i => by split <;> simp [mass_nonneg])
      (fun i => by split <;> simp [mass_nonneg]) (law_total A).summable
  exact (hp s).tsum_le_tsum (fun i => by
    by_cases hi : i ∈ s
    · simp [hi,h hi]
    · simp [hi];split <;> simp [mass_nonneg]) (hp t)
theorem prob_pos (A : Chan) (s : Set ℕ) : 0 ≤ prob A s :=
  tsum_nonneg fun i => by split <;> simp [mass_nonneg]

def concentrates (A : SeriesChan) (R : ℝ) := ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => prob (A n) {k | ε ≤ |(k:ℝ) / n - R|}) atTop (𝓝 0)

def sharp (A : SeriesChan) (R : ℝ) :=
  (∀ r : ℝ, 0 ≤ r → r < R → tx A (labels r)) ∧
  (∀ r : ℝ, R < r → Tendsto (fun n => pm (A n) (labels r n)) atTop (𝓝 0))

variable {A : SeriesChan} {R : ℝ}

theorem sharp_iff (hr : 0 ≤ R) : FirstEquiv A (ref R) ↔ sharp A R := by
  constructor
  · rintro ⟨ht,hs⟩
    refine ⟨tx_of_first ht hr,?_⟩
    obtain ⟨d,hd,he⟩ := hs
    intro r h
    have hl : Tendsto (rate (fun n => labels R n * d n)) atTop (𝓝 R) := by
      have hh := (rate_labels hr).add (show Tendsto (rate d) atTop (𝓝 0) from hd)
      rw [add_zero] at hh
      simpa only [show rate (fun n => labels R n * d n) =
        fun n => rate (labels R) n + rate d n from funext (rate_mul _ _)] using hh
    have ht' := he.add (ratio_zero hl (rate_labels (hr.trans h.le)) h)
    rw [zero_add] at ht'
    refine squeeze_zero (fun n => (pm_unit _ _).1) (fun n => ?_) ht'
    have hh := sub_le_iff_le_add.mp (code_lower (A n) (labels r n) (labels R n * d n))
    simpa only [ref,tag_link_err,labels] using hh
  · rintro ⟨ht,hs⟩
    rw [FirstEquiv,first_tx hr,first_sim hr]
    constructor
    · intro r h
      by_cases hn : r < 0
      · exact (tx_cut (A:=A) (R:=0)).mpr (EReal.coe_zero.le.trans (ctx_nonnegative A)) r hn
      obtain ⟨u,hu,hu'⟩ := exists_between h
      have hp := (le_of_not_gt hn).trans hu.le
      exact ⟨_,ht u hp hu',(rate_labels hp).eventually (le_mem_nhds hu)⟩
    · intro r h
      obtain ⟨u,hu,hu'⟩ := exists_between h
      have hp := hr.trans hu.le
      refine ⟨labels u,?_,(rate_labels hp).eventually (ge_mem_nhds hu')⟩
      exact squeeze_zero (fun _ => err_nn _ _) (fun n =>
        (code_upper_even (A n) (labels u n)).trans (pm_antitone _
          (show labels u n ≤ 2*labels u n from by
            change (labels u n).val ≤ 2*(labels u n).val; omega))) (hs u hu)

theorem rate_floor (r : ℝ) (n : ℕ) : rate (labels r) n = (⌊n*r⌋₊:ℝ)/n := by
  rw [rate,labels,powTwo_bits]

theorem concentration (hr : 0 ≤ R) : sharp A R ↔ concentrates A R := by
  constructor
  · rintro ⟨ht,hs⟩ ε hε
    let u := max 0 (R-ε/2)
    let v := R+ε/2
    have hu : 0 ≤ u := le_max_left _ _
    have h1 : R-ε < u := lt_max_of_lt_right (by linarith)
    have h2 : R < v := by unfold v; linarith
    have h3 : v < R+ε := by unfold v; linarith
    have h4 : u ≤ R := max_le hr (by linarith)
    have lo : tx A (labels u) := by
      rcases h4.eq_or_lt with h|h
      · have he : u = 0 := by unfold u at *; rcases max_choice 0 (R-ε/2) with e|e <;> linarith
        have hz : ∀ n, err (A n) (J (labels u n)) = 0 := by
          intro n
          rw [he,labels,mul_zero,Nat.floor_zero]
          exact (err_zero _ _).mpr ((lower_iff _ _).mpr (a _).pos)
        simp [tx,hz]
      exact ht _ hu h
    have hl := Tendsto.add lo (hs _ h2)
    rw [zero_add] at hl
    apply squeeze_zero' (Eventually.of_forall fun _ => prob_pos _ _) _ hl
    filter_upwards [eventually_gt_atTop (0:ℕ),(rate_labels hu).eventually (lt_mem_nhds h1),
      (rate_labels (hr.trans h2.le)).eventually (gt_mem_nhds h3)] with n hn hl' hu'
    rw [rate_floor] at hl' hu'
    have hle := Nat.floor_mono (mul_le_mul_of_nonneg_left (h4.trans h2.le) (Nat.cast_nonneg n))
    apply le_trans _ (le_of_eq ((outside (A n) _ _ hle).trans (by
      simp only [labels,err,pm_loss,survival])))
    apply prob_mono
    intro i hi
    rw [Set.mem_setOf_eq,le_abs] at hi
    rcases hi with hi|hi
    · right
      exact (Nat.cast_le (α:=ℝ)).mp ((div_le_div_iff_of_pos_right ((Nat.cast_pos (α:=ℝ)).mpr hn)).mp (by linarith))
    · left
      exact (Nat.cast_lt (α:=ℝ)).mp ((div_lt_div_iff_of_pos_right ((Nat.cast_pos (α:=ℝ)).mpr hn)).mp (by linarith))
  · intro h
    constructor
    · intro r h0 hr'
      let ε := (R-r)/2
      have he : 0 < ε := by dsimp [ε];linarith
      apply squeeze_zero' (Eventually.of_forall fun _ => err_nn _ _) _ (h ε he)
      filter_upwards [eventually_gt_atTop (0:ℕ),
        (rate_labels h0).eventually (gt_mem_nhds (show r < R-ε by dsimp [ε];linarith))]
        with n hn hu
      rw [rate_floor] at hu
      rw [labels,← law_below]
      refine prob_mono _ fun i hi => ?_
      have hi' := div_lt_div_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr
        (show i < ⌊n*r⌋₊ from hi)) (Nat.cast_pos.mpr hn)
      change ε ≤ |(i:ℝ)/n - R|
      exact le_abs.mpr (Or.inr (by linarith))
    · intro r hr'
      let ε := (r-R)/2
      have he : 0 < ε := by dsimp [ε]; linarith
      apply squeeze_zero' (Eventually.of_forall fun _ => (pm_unit _ _).1) _ (h ε he)
      filter_upwards [eventually_gt_atTop (0:ℕ),(rate_labels (hr.trans hr'.le)).eventually
        (lt_mem_nhds (show R+ε < r by dsimp [ε];linarith))] with n hn hl
      rw [rate_floor] at hl
      rw [labels,← law_tail]
      refine prob_mono _ fun i hi => ?_
      have hi' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
        (show ⌊n*r⌋₊ ≤ i from hi)) (Nat.cast_nonneg n)
      change ε ≤ |(i:ℝ)/n - R|
      exact le_abs.mpr (Or.inl (by linarith))

theorem first_concentrate (A : SeriesChan) (hr : 0 ≤ R) :
    (FirstEquiv A (ref R) ↔ Ctx A = (R:EReal) ∧ Csim A = (R:EReal)) ∧
    (FirstEquiv A (ref R) ↔ concentrates A R) :=
  ⟨reversible_rates A hr,(sharp_iff hr).trans (concentration hr)⟩
end Info.Scale
