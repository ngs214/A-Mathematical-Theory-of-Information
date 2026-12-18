import Information.Profiles
import Information.Concentration
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Prediction

def m (R : ℝ) (n : ℕ) := ⌊n*R⌋₊
def L (f : Test) (k : ℕ) := eval (J (powTwo k)) f
theorem L_mono (f : Test) : Monotone (L f) := by
  intro k l h
  exact value_mono ((J_ord _ _).mpr (show 2^k ≤ 2^l by exact Nat.pow_le_pow_right (by decide) h)) _
theorem eval_range (A : Chan) (f : Test) : eval A f ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨C,_,he⟩ := H_attain A.W f.test.F
  unfold eval
  rw [he]
  refine ⟨sum_nonneg fun _ _ => sum_nonneg fun x _ => mul_nonneg
    (f.test.nonneg _ _) (Law.nonneg _ _), le_trans ?_ f.test.norm⟩
  exact sum_le_sum fun x _ => by
    simpa only [mul_comm] using (C x).avg_le (f.test.F x) (le_peak _)

def lossAt (half : Bool) (a x b : ℝ) :=
  if half then (b-a)/2 else max (b-x) (x-a)
def spread (R η : ℝ) (half : Bool) (n : ℕ) (f : Test) :=
  lossAt half (L f (m R n-m η n)) (L f (m R n)) (L f (m R n+m η n))

structure Family where
  sets : ℕ → Set Test
  ne : ∀ n, (sets n).Nonempty
instance (F : Family) (n : ℕ) : Nonempty (F.sets n) := (F.ne n).to_subtype
def predictor (F : Family) := ∀ n, F.sets n → ℝ
def original (F : Family) (R : ℝ) : predictor F := fun n f => L f.val (m R n)
def middle (F : Family) (R η : ℝ) : predictor F := fun n f =>
  (L f.val (m R n - m η n) + L f.val (m R n + m η n))/2

variable (F : Family) (R η : ℝ) (half : Bool)
def high (n : ℕ) := ⨆ f : F.sets n, spread R η half n f.val
def edge := limsup (high F R η half) atTop
def D (F : Family) (R : ℝ) (half : Bool) := ⨅ η : Set.Ioi (0:ℝ), edge F R η.val half
def E (F : Family) (R : ℝ) (P : predictor F) : EReal :=
  ⨆ A : {A : SeriesChan // FirstEquiv A (ref R)},
    limsup (fun n => ⨆ f : F.sets n, ((|eval (A.val n) f.val - P n f|:ℝ) : EReal)) atTop

theorem spread_range (n : ℕ) (f : Test) : spread R η half n f ∈ Set.Icc (0:ℝ) 1 := by
  have he (k) : 0 ≤ L f k ∧ L f k ≤ 1 := eval_range _ _
  have h₁ := L_mono f (Nat.sub_le (m R n) (m η n))
  have h₂ := L_mono f (Nat.le_add_right (m R n) (m η n))
  have hl := (he (m R n-m η n)).1
  have hu := (he (m R n+m η n)).2
  simp only [spread,lossAt,Set.mem_Icc]
  split_ifs
  · constructor <;> linarith
  exact ⟨le_max_of_le_left (by linarith),max_le (by linarith) (by linarith)⟩

theorem spread_le (n : ℕ) (f : F.sets n) : spread R η half n f.val ≤ high F R η half n :=
  le_ciSup (show BddAbove (Set.range fun g : F.sets n => spread R η half n g.val)
    from ⟨1, by rintro _ ⟨g,rfl⟩;exact (spread_range _ _ _ _ _).2⟩) f

theorem high_range (n : ℕ) : 0 ≤ high F R η half n ∧ high F R η half n ≤ 1 := by
  let f := Classical.arbitrary (F.sets n)
  exact ⟨(spread_range R η half n f.val).1.trans (spread_le F R η half n f),
    ciSup_le fun g => (spread_range R η half n g.val).2⟩
theorem hi_upper : IsBoundedUnder (· ≤ ·) atTop (high F R η half) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (high_range F R η half n).2)
theorem hi_lower : IsCoboundedUnder (· ≤ ·) atTop (high F R η half) :=
  (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
    (high_range F R η half n).1)).isCoboundedUnder_le
theorem edge_nn : 0 ≤ edge F R η half :=
  le_limsup_of_le (hi_upper _ _ _ _) fun b hb => by
    obtain ⟨n,hn⟩ := hb.exists
    exact (high_range _ _ _ _ _).1.trans hn

theorem edge_mono : Monotone (fun η => edge F R η half) := by
  intro a b h
  refine limsup_le_limsup ?_ (hi_lower _ _ _ _) (hi_upper _ _ _ _)
  filter_upwards with n
  apply ciSup_le
  intro f
  apply le_trans _ (spread_le F R b half n f)
  have hs : m a n ≤ m b n := Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  have hl := L_mono f.val (Nat.sub_le_sub_left hs (m R n))
  have hu := L_mono f.val (Nat.add_le_add_left hs (m R n))
  unfold spread lossAt
  split_ifs
  · linarith
  exact max_le_max (by linarith) (by linarith)

theorem D_le (hη : 0 < η) : D F R half ≤ edge F R η half :=
  ciInf_le (f:=fun a : Set.Ioi (0:ℝ) => edge F R a.val half)
    ⟨0,by rintro _ ⟨a,rfl⟩;exact edge_nn _ _ _ _⟩ ⟨η,hη⟩
theorem D_nn : 0 ≤ D F R half := le_ciInf fun _ => edge_nn _ _ _ _
theorem D_limit : Tendsto (fun η => edge F R η half) (𝓝[>] 0) (𝓝 (D F R half)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with η hη using hx.trans_le (D_le _ _ _ _ hη)
  intro x hx
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.property)] with η hη
  exact ((edge_mono F R half) (show η < a.val from hη).le).trans_lt ha
end Info.Scale.Prediction
