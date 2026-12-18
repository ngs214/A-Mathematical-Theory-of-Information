import Information.BudgetLower
noncomputable section
open Filter Topology
namespace Info.Scale.Prediction
variable (F : Family) (R η : ℝ)
def width (n : ℕ) := ⨆ f : F.sets n, L f.val (m R n + m η n) - L f.val (m R n - m η n)
def dev (A : SeriesChan) (n : ℕ) :=
  ⨆ f : F.sets n, |eval (A n) f.val - original F R n f|

theorem width_sup : width F R η = fun n => 2 * high F R η true n := by
  funext n
  unfold width high
  rw [Real.mul_iSup_of_nonneg (by norm_num)]
  congr 1
  funext f
  simp [spread,lossAt]
  ring

theorem width_edge : limsup (width F R η) atTop = 2 * edge F R η true := by
  rw [width_sup]
  have hl := (isBoundedUnder_of_eventually_ge (u:=fun n => 2 * high F R η true n)
    (Eventually.of_forall fun n => mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (high_range F R η true n).1)).isCoboundedUnder_le (l:=atTop)
  have hu := isBoundedUnder_of_eventually_le (u:=fun n => 2 * high F R η true n)
    (f:=atTop) (Eventually.of_forall fun n => mul_le_mul_of_nonneg_left
      (high_range F R η true n).2 (by norm_num : (0:ℝ) ≤ 2))
  apply le_antisymm
  · apply (limsup_le_iff hl hu).mpr
    intro y hy
    filter_upwards [eventually_lt_of_limsup_lt (show edge F R η true < y/2 by linarith)
      (hi_upper F R η true)] with n hn using by linarith
  apply (le_limsup_iff hl hu).mpr
  intro y hy
  exact (frequently_lt_of_lt_limsup (hi_lower F R η true)
    (show y/2 < edge F R η true by linarith)).mono fun n hn => by linarith

theorem width_limit :
    Tendsto (fun η => limsup (width F R η) atTop) (𝓝[>] 0) (𝓝 (2 * D F R true)) := by
  simp_rw [width_edge]
  exact (D_limit F R true).const_mul 2

theorem original_budget (hr : 0 ≤ R) :
    (∀ A : SeriesChan, FirstEquiv A (ref R) → Tendsto (dev F R A) atTop (𝓝 0)) ↔
    Tendsto (fun η => limsup (width F R η) atTop) (𝓝[>] 0) (𝓝 0) := by
  have he (A : SeriesChan) (n : ℕ) (f : F.sets n) :
      |eval (A n) f.val - original F R n f| ≤ dev F R A n := by
    refine le_ciSup (f:=fun g : F.sets n => |eval (A n) g.val - original F R n g|)
      ⟨1,?_⟩ f
    rintro _ ⟨g,rfl⟩
    have h1 := eval_range (A n) g.val
    have h2 : original F R n g ∈ Set.Icc (0:ℝ) 1 := eval_range _ _
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  constructor
  · intro h
    have hh : E F R (original F R) ≤ ((0:ℝ):EReal) := by
      apply E_le
      intro A ha x hx
      filter_upwards [(h A ha).eventually (gt_mem_nhds hx)] with n hn
      exact fun f => (he A n f).trans hn.le
    have hd := EReal.coe_le_coe_iff.mp
      ((lower (half:=true) (original F R) (by simp)).trans hh)
    simpa [le_antisymm hd (D_nn F R true)] using width_limit F R
  intro h A ha
  have hd : D F R true = 0 := by linarith [tendsto_nhds_unique (width_limit F R) h]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun n =>
      hx.trans_le ((abs_nonneg _).trans (he A n (Classical.arbitrary _)))
  intro x hx
  obtain ⟨η,hη⟩ := exists_lt_of_ciInf_lt (show D F R true < x/4 by linarith)
  filter_upwards [band hr η.property ha (show 0 < x/4 by linarith),
    eventually_lt_of_limsup_lt hη (hi_upper F R η.val true)] with n hn hu
  apply lt_of_le_of_lt _ (show 3*x/4 < x by linarith)
  apply ciSup_le
  intro f
  have ht := (spread_le F R η.val true n f).trans_lt hu
  simp only [spread,lossAt,if_true] at ht
  obtain ⟨hl,hu'⟩ := hn f.val
  have hl' := L_mono f.val (Nat.sub_le (m R n) (m η.val n))
  have hu'' := L_mono f.val (Nat.le_add_right (m R n) (m η.val n))
  unfold original
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Info.Scale.Prediction
