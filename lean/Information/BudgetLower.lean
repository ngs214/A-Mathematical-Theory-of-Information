import Information.BudgetUpper
noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale.Prediction
variable {R η : ℝ} {F : Family} {half : Bool}

theorem pad {j h : ℕ → ℕ} (hs : Tendsto (fun n => (h n : ℝ)/n) atTop (𝓝 0))
    (hk : ∀ n, m R n - h n ≤ j n ∧ j n ≤ m R n + h n) :
    FirstEquiv (fun n => J (powTwo (j n))) (ref R) := by
  constructor
  · apply perfect h hs
    intro n
    apply label_capacity
    change 2^(m R n) ≤ 2^(h n)*2^(j n)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := hk n
    omega
  apply perfect h hs
  intro n
  apply label_capacity
  change 2^(j n) ≤ 2^(h n)*2^(m R n)
  rw [← pow_add,Nat.add_comm]
  exact Nat.pow_le_pow_right (by decide) (hk n).2

theorem select_blocks {p : ℕ → ℕ → Prop} (h : ∀ i, ∃ᶠ n in atTop, p i n) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, p i (u i) := by
  choose f hf using fun i b => ((h i).and_eventually (eventually_gt_atTop b)).exists
  let u := Nat.rec (motive:=fun _ => ℕ) (f 0 0) (fun i n => f (i+1) n)
  refine ⟨u,strictMono_nat_of_lt_succ (fun i => (hf (i+1) (u i)).2),?_⟩
  rintro (_|i)
  · exact (hf 0 0).1
  exact (hf (i+1) (u i)).1

def step (i : ℕ) : ℝ := 1 / (i+1:ℝ)
theorem step_pos (i : ℕ) : 0 < step i := by unfold step;positivity

theorem fill {u : ℕ → ℕ} (hu : StrictMono u) (k : ℕ → ℕ)
    (hk : ∀ i, m R (u i)-m (step i) (u i) ≤ k i ∧ k i ≤ m R (u i)+m (step i) (u i)) :
    ∃ A : SeriesChan, FirstEquiv A (ref R) ∧ ∀ i, A (u i) = J (powTwo (k i)) := by
  let j := fun n => if h : ∃ i, u i = n then k h.choose else m R n
  let d := fun n => if h : ∃ i, u i = n then m (step h.choose) n else 0
  have hs : Tendsto (fun n => (d n : ℝ)/n) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · exact fun x hx => Eventually.of_forall fun n => hx.trans_le (by positivity)
    intro x hx
    obtain ⟨b,hb⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx))
    filter_upwards [eventually_ge_atTop (u b),eventually_gt_atTop (0:ℕ)] with n hn hn'
    simp only [d]
    split
    next h =>
      have he := h.choose_spec
      have he' : b ≤ h.choose := hu.le_iff_le.mp (by rwa [he])
      apply lt_of_le_of_lt _ (hb h.choose he')
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn'),mul_comm]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (step_pos _).le)
    simp [hx]
  refine ⟨_,pad (j:=j) hs ?_,?_⟩
  · intro n
    dsimp [j,d]
    split
    next h =>
      have hj := hk h.choose
      rwa [h.choose_spec] at hj
    simp
  intro i
  have hh : ∃ a, u a = u i := ⟨i,rfl⟩
  simp only [j,dif_pos hh,hu.injective hh.choose_spec]

theorem bad_blocks (P : predictor F) (hp : half = false → P = original F R)
    {x : ℝ} (hx : x < D F R half) (i : ℕ) :
    ∃ᶠ n in atTop, ∃ k, (m R n-m (step i) n ≤ k ∧ k ≤ m R n+m (step i) n) ∧
      ∃ f : F.sets n, x < |L f.val k - P n f| := by
  have hh := frequently_lt_of_lt_limsup (hi_lower F R (step i) half)
    (hx.trans_le (D_le _ _ _ _ (step_pos i)))
  apply hh.mono
  intro n hn
  obtain ⟨f,hf⟩ := (lt_ciSup_iff (f:=fun f : F.sets n => spread R (step i) half n f.val)
    ⟨1,by rintro _ ⟨g,rfl⟩;exact (spread_range _ _ _ _ _).2⟩).mp hn
  let l := m R n-m (step i) n
  let r := m R n+m (step i) n
  have hl : l ≤ r := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  by_cases he : x < |L f.val l - P n f|
  · exact ⟨l,⟨le_rfl,hl⟩,f,he⟩
  refine ⟨r,⟨hl,le_rfl⟩,f,?_⟩
  by_contra! hu
  have hu' := (abs_le.mp hu).2
  have he' := (abs_le.mp (le_of_not_gt he)).1
  change x < lossAt half (L f.val l) _ (L f.val r) at hf
  cases half
  · rw [hp rfl] at hu' he'
    simp only [lossAt,Bool.false_eq_true,if_false,lt_max_iff] at hf
    unfold original at hu' he'
    rcases hf with h|h <;> linarith
  simp only [lossAt,if_true] at hf
  linarith

theorem lower (P : predictor F) (hp : half = false → P = original F R) :
    (D F R half:EReal) ≤ E F R P := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real h
  obtain ⟨u,hu,hb⟩ := select_blocks (bad_blocks P hp (EReal.coe_lt_coe_iff.mp hx'))
  choose k hk hk' using hb
  obtain ⟨A,ha,hk''⟩ := fill hu k hk
  obtain ⟨i,hi⟩ := (hu.tendsto_atTop.eventually (E_lt P hx A ha)).exists
  obtain ⟨f,hf⟩ := hk' i
  specialize hi f
  rw [hk''] at hi
  exact not_lt_of_ge hi.le hf

theorem budget_prediction (F : Family) (hr : 0 ≤ R) :
    E F R (original F R) = (D F R false:EReal) ∧
    optimal F R = (D F R true:EReal) :=
  ⟨le_antisymm (upper F hr false) (lower _ fun _ => rfl),
    le_antisymm (upper F hr true) (le_iInf fun P => lower P (by simp))⟩
end Info.Scale.Prediction
