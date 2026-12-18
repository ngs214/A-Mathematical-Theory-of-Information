import Information.Shift
import Information.ScaleSim

noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale

def labels (R : ℝ) (n : ℕ) := powTwo ⌊n*R⌋₊
def rate (m : ℕ → ℕ+) (n : ℕ) := bits (m n).val / n

theorem rate_mul (m d : ℕ → ℕ+) (n : ℕ) :
    rate (fun k => m k * d k) n = rate m n + rate d n := by
  rw [rate,bits_mul,add_div];rfl

theorem rate_le {m k : ℕ → ℕ+} {n : ℕ} (hn : 0 < n) :
    rate m n ≤ rate k n ↔ m n ≤ k n := by
  rw [rate,rate,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn),bits_le]

theorem rate_labels {R : ℝ} (hr : 0 ≤ R) : Tendsto (rate (labels R)) atTop (𝓝 R) := by
  have ht : Tendsto (fun n : ℕ => R - 1 / (n:ℝ)) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x:=R)).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rate,labels,powTwo_bits,le_div_iff₀ (Nat.cast_pos.mpr hn),sub_mul,
      div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    linarith [Nat.lt_floor_add_one ((n:ℝ)*R)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rate,labels,powTwo_bits,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm R]
    exact Nat.floor_le (by positivity)

theorem rate_eventually {m k : ℕ → ℕ+} {x y : ℝ} (hx : Tendsto (rate m) atTop (𝓝 x))
    (hy : Tendsto (rate k) atTop (𝓝 y)) (h : x < y) :
    ∀ᶠ n in atTop, m n ≤ k n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),hx.eventually_lt hy h] with n hn hl
  exact (rate_le hn).mp hl.le

theorem ratio_zero {m k : ℕ → ℕ+} {x y : ℝ} (hx : Tendsto (rate m) atTop (𝓝 x))
    (hy : Tendsto (rate k) atTop (𝓝 y)) (h : x < y) :
    Tendsto (fun n => ((m n).val:ℝ) / (k n).val) atTop (𝓝 0) := by
  let g := fun n => rate k n - rate m n
  have hg : Tendsto g atTop (𝓝 (y-x)) := hy.sub hx
  have hl : Tendsto (fun n : ℕ => g n * (n:ℝ)) atTop atTop :=
    hg.pos_mul_atTop (sub_pos.mpr h) tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hl.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,g,rate,← sub_div,div_mul_cancel₀ _ ((Nat.cast_pos (α:=ℝ)).mpr hn).ne',
    bits,Real.logb]
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    neg_sub,Real.exp_sub,Real.exp_log (Nat.cast_pos.mpr (m n).pos),
    Real.exp_log (Nat.cast_pos.mpr (k n).pos)]

def tx (A : SeriesChan) (m : ℕ → ℕ+) :=
  Tendsto (fun n => err (A n) (J (m n))) atTop (𝓝 0)
def simulate (A : SeriesChan) (m : ℕ → ℕ+) :=
  Tendsto (fun n => err (J (m n)) (A n)) atTop (𝓝 0)

def txCut (A : SeriesChan) (R : ℝ) :=
  ∀ r : ℝ, r < R → ∃ m, tx A m ∧ ∀ᶠ n in atTop, r ≤ rate m n
def simCut (A : SeriesChan) (R : ℝ) :=
  ∀ r : ℝ, R < r → ∃ m, simulate A m ∧ ∀ᶠ n in atTop, rate m n ≤ r

variable {A : SeriesChan} {R : ℝ}
theorem tx_of_first (h : First A (ref R)) (hr : 0 ≤ R) :
    ∀ r : ℝ, 0 ≤ r → r < R → tx A (labels r) := by
  obtain ⟨d,hd,he⟩ := h
  intro r hr' hl
  have ht : Tendsto (rate (fun n => d n * labels r n)) atTop (𝓝 r) := by
    simp only [show rate (fun n => d n * labels r n) = fun n => rate d n + rate (labels r) n
      from funext (rate_mul _ _)]
    simpa only [zero_add] using (show Tendsto (rate d) atTop (𝓝 0) from hd).add (rate_labels hr')
  have hu := he.add (ratio_zero ht (rate_labels hr) hl)
  rw [zero_add] at hu
  exact squeeze_zero (fun _ => err_nn _ _) (fun n =>
    err_of_shift (A n) (labels R n) (d n) (labels r n)) hu

theorem first_tx (hr : 0 ≤ R) : First A (ref R) ↔ txCut A R := by
  constructor
  · intro h r hlt
    by_cases hh : r < 0
    · refine ⟨fun _ => 1,?_,Eventually.of_forall fun n => hh.le.trans
        (div_nonneg (bits_nonneg _) (Nat.cast_nonneg _))⟩
      have he : ∀ n, err (A n) (J 1) = 0 := fun n =>
        (err_zero _ _).mpr ((lower_iff _ _).mpr (a (A n)).pos)
      unfold tx
      simp [he]
    · obtain ⟨u,hru,hu⟩ := exists_between hlt
      have hp := (le_of_not_gt hh).trans hru.le
      exact ⟨labels u,tx_of_first h hr u hp hu,(rate_labels hp).eventually (le_mem_nhds hru)⟩
  · intro h
    apply small_aux.mpr
    intro ε hε
    obtain ⟨m,hm,hl⟩ := h (R - ε/4) (by linarith)
    let d := labels (ε/2)
    have hd : Tendsto (rate d) atTop (𝓝 (ε/2)) := rate_labels (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℕ),hl,
      hd.eventually (gt_mem_nhds (show ε/2 < 3*ε/4 by linarith)),
      hd.eventually (lt_mem_nhds (show ε/3 < ε/2 by linarith)),
      (rate_labels hr).eventually (gt_mem_nhds (show R < R+ε/12 by linarith)),
      (show Tendsto _ _ _ from hm).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
        with n hn hm' hdu hdl hl' he
    have hcap : labels R n ≤ m n * d n := by
      apply (rate_le (m:=labels R) (k:=fun i => m i*d i) hn).mp
      rw [rate_mul]
      change rate d n < _ at hdu
      change _ < rate d n at hdl
      change rate (labels R) n < _ at hl'
      linarith
    have htag : ref R n ≤ tag (J (m n)) (d n) :=
      ((J_ord _ _).mpr hcap).trans (tag_link _ _).2
    refine ⟨d n,?_⟩
    exact lt_of_le_of_lt (add_le_add (le_refl (rate d n))
      ((err_mono htag _).trans (tag_err _ _ _))) ((add_lt_add hdu he).trans_eq (by ring))

theorem first_sim (hr : 0 ≤ R) : First (ref R) A ↔ simCut A R := by
  constructor
  · rintro ⟨d,hd,he⟩ r hlt
    refine ⟨fun n => labels R n * d n,?_,?_⟩
    · unfold simulate
      simp only [ref,tag_link_err] at he
      exact he
    · have ht := (rate_labels hr).add (show Tendsto (rate d) atTop (𝓝 0) from hd)
      rw [add_zero] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hlt)] with n hn
      rw [rate_mul]
      exact le_of_lt hn
  · intro h
    apply small_aux.mpr
    intro ε hε
    obtain ⟨m,hm,hl⟩ := h (R + ε/4) (by linarith)
    let d := labels (ε/2)
    have hd : Tendsto (rate d) atTop (𝓝 (ε/2)) := rate_labels (by positivity)
    filter_upwards [eventually_gt_atTop (0:ℕ),hl,
      hd.eventually (gt_mem_nhds (show ε/2 < 3*ε/4 by linarith)),
      ((rate_labels hr).add hd).eventually (lt_mem_nhds (show R+ε/4 < R+ε/2 by linarith)),
      (show Tendsto _ _ _ from hm).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
        with n hn hm' hdu hdl he
    have hcap : m n ≤ labels R n * d n := by
      apply (rate_le (m:=m) (k:=fun i => labels R i*d i) hn).mp
      rw [rate_mul]
      exact hm'.trans (le_of_lt hdl)
    have htag : J (m n) ≤ tag (ref R n) (d n) :=
      ((J_ord _ _).mpr hcap).trans (tag_link _ _).2
    exact ⟨d n,lt_of_le_of_lt (add_le_add (le_refl (rate d n)) (err_anti htag _))
      ((add_lt_add hdu he).trans_eq (by ring))⟩
end Info.Scale
