import Information.Budget
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale.Prediction
variable {A : SeriesChan} {R η : ℝ} {F : Family} {half : Bool}

theorem E_le (P : predictor F) {r : ℝ}
    (h : ∀ A : SeriesChan, FirstEquiv A (ref R) → ∀ x : ℝ, r < x →
      ∀ᶠ n in atTop, ∀ f : F.sets n, |eval (A n) f.val - P n f| ≤ x) :
    E F R P ≤ (r:EReal) := by
  refine iSup_le fun A => (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_
  intro y hy
  obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real hy
  filter_upwards [h A.val A.property x (EReal.coe_lt_coe_iff.mp hx)] with n hn
  exact iSup_le fun f => (EReal.coe_le_coe_iff.mpr (hn f)).trans hx'.le

theorem E_lt (P : predictor F) {x : ℝ} (h : E F R P < (x:EReal))
    (A : SeriesChan) (ha : FirstEquiv A (ref R)) :
    ∀ᶠ n in atTop, ∀ f : F.sets n, |eval (A n) f.val - P n f| < x := by
  have hh := lt_of_le_of_lt (le_iSup _ (⟨A,ha⟩ : {B // FirstEquiv B (ref R)})) h
  filter_upwards [eventually_lt_of_limsup_lt hh] with n hn
  exact fun f => EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (le_iSup (fun g : F.sets n => ((|eval (A n) g.val - P n g|:ℝ) : EReal)) f) hn)

theorem band (hr : 0 ≤ R) (hη : 0 < η) (ha : FirstEquiv A (ref R)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ f : Test, L f (m R n - m η n) - δ ≤ eval (A n) f ∧
      eval (A n) f ≤ L f (m R n + m η n) + δ := by
  have h := ((first_concentrate A hr).2.mp ha (η/2) (half_pos hη)).eventually (gt_mem_nhds hd)
  have hl := (rate_labels hr).sub (rate_labels hη.le)
  have hu := (rate_labels hr).add (rate_labels hη.le)
  filter_upwards [h, eventually_gt_atTop (0:ℕ),hl.eventually (gt_mem_nhds
    (show R-η < R-η/2 by linarith)),hu.eventually (lt_mem_nhds (show R+η/2 < R+η by linarith))]
    with n hn hn' hlo hhi
  simp only [rate_floor] at hlo hhi
  have h1 : prob (A n) {i | i < m R n - m η n} ≤ δ := by
    apply le_trans _ hn.le
    apply prob_mono
    intro i hi
    have he : i + m η n < m R n := by change i < m R n - m η n at hi; omega
    have he' := div_lt_div_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr he) (Nat.cast_pos.mpr hn')
    rw [Nat.cast_add,add_div] at he'
    unfold m at he'
    change η / 2 ≤ |(i:ℝ) / n - R|
    exact le_abs.mpr (Or.inr (by linarith))
  have h2 : prob (A n) {i | m R n + m η n < i} ≤ δ := by
    apply le_trans _ hn.le
    apply prob_mono
    intro i hi
    have he' := div_lt_div_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr
      (show m R n + m η n < i from hi)) (Nat.cast_pos.mpr hn')
    rw [Nat.cast_add,add_div] at he'
    unfold m at he'
    change η / 2 ≤ |(i:ℝ) / n - R|
    exact le_abs.mpr (Or.inl (by linarith))
  intro f
  rcases isEmpty_or_nonempty f.X with hh|hh
  · simp only [L,eval,empty_val];constructor <;> linarith
  have hv := window_values (A n) (m R n-m η n) (m R n+m η n) f.test.F
    f.test.nonneg f.test.norm
  exact ⟨(sub_le_sub_left h1 _).trans hv.1,hv.2.trans (add_le_add le_rfl h2)⟩

def center (F : Family) (R η : ℝ) (half : Bool) : predictor F :=
  if half then middle F R η else original F R

theorem edge_upper (F : Family) (hr : 0 ≤ R) (hη : 0 < η) (half : Bool) :
    E F R (center F R η half) ≤ (edge F R η half:EReal) := by
  apply E_le
  intro A ha x hx
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  filter_upwards [band hr hη ha (sub_pos.mpr hy'),eventually_lt_of_limsup_lt hy
    (hi_upper F R η half)] with n hn hu
  intro f
  have ht := (spread_le F R η half n f).trans_lt hu
  obtain ⟨hl,hu'⟩ := hn f.val
  cases half
  · simp only [spread,lossAt,Bool.false_eq_true,if_false,max_lt_iff] at ht
    simp only [center,Bool.false_eq_true,if_false,original]
    exact abs_le.mpr ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  simp only [spread,lossAt,if_true] at ht
  simp only [center,if_true,middle]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def optimal (F : Family) (R : ℝ) := ⨅ P : predictor F, E F R P
def target (F : Family) (R : ℝ) (half : Bool) : EReal :=
  if half then optimal F R else E F R (original F R)

theorem upper (F : Family) (hr : 0 ≤ R) (half : Bool) :
    target F R half ≤ (D F R half:EReal) := by
  by_contra! h
  obtain ⟨r,hr',hh⟩ := EReal.exists_between_coe_real h
  obtain ⟨η,hη⟩ := exists_lt_of_ciInf_lt (EReal.coe_lt_coe_iff.mp hr')
  have hu := ((edge_upper F hr η.property half).trans_lt (EReal.coe_lt_coe_iff.mpr hη)).trans hh
  cases half
  · exact (lt_irrefl _ hu)
  exact not_le_of_gt hu (iInf_le (E F R) (middle F R η.val))
end Info.Scale.Prediction
