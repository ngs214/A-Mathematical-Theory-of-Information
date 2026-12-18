import Information.ScoreLimits
noncomputable section
open Filter Topology
namespace Info.Scale.Score
def concentrated (A : SeriesChan) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => prob (A n) {k | ε ≤ |X n k-r|}) atTop (𝓝 0)
def back (x : ℝ) := x/(1-x)
variable {A : SeriesChan} {R : ℝ}

theorem a_unit (hr : 0 ≤ R) : 0 ≤ a R ∧ a R < 1 :=
  ⟨div_nonneg hr (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
theorem recover (hr : 0 ≤ R) : back (a R) = R := by
  unfold back a
  field_simp
theorem a_back {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : 0 ≤ back x ∧ a (back x) = x := by
  have h' := sub_pos.mpr h
  refine ⟨div_nonneg hx h'.le,?_⟩
  unfold back a
  field_simp

theorem compactify {n : ℕ} (hn : 0 < n) (k : ℕ) :
    X n k = a (min ((k:ℝ)/n) (n:ℝ)) := by
  have he : min ((k:ℝ)/n) (n:ℝ) = (min k (n^2):ℕ)/(n:ℝ) := by
    rw [Nat.cast_min,Nat.cast_pow,← min_div_div_right (Nat.cast_nonneg n)]
    congr 1
    field_simp
    ring
  rw [he]
  unfold a X z
  field_simp

theorem transform (A : SeriesChan) (hr : 0 ≤ R) :
    concentrates A R ↔ concentrated A (a R) := by
  constructor
  · intro h ε hε
    have ha : ContinuousAt a R := continuousAt_id.div (continuousAt_const.add continuousAt_id)
      (by simp;linarith)
    obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp ha ε hε
    apply squeeze_zero' (Eventually.of_forall fun n => prob_pos _ _) _ (h δ hδ)
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop R)] with n hn hn'
    apply prob_mono
    intro i hi
    change δ ≤ |(i:ℝ)/n-R|
    change ε ≤ |X n i-a R| at hi
    rw [compactify hn] at hi
    by_contra! hh
    apply not_lt_of_ge hi
    rw [← Real.dist_eq]
    apply hg
    rw [Real.dist_eq,abs_lt]
    obtain ⟨l,u⟩ := abs_lt.mp hh
    constructor
    · rw [lt_sub_iff_add_lt,lt_min_iff]
      constructor <;> linarith
    linarith [min_le_left ((i:ℝ)/n) (n:ℝ)]
  intro h ε hε
  have ha : ContinuousAt back (a R) := continuousAt_id.div (continuousAt_const.sub continuousAt_id)
    (sub_pos.mpr (a_unit hr).2).ne'
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp ha ε hε
  apply squeeze_zero' (Eventually.of_forall fun n => prob_pos _ _) _ (h δ hδ)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (R+ε))] with n hn hn'
  apply prob_mono
  intro i hi
  change ε ≤ |(i:ℝ)/n-R| at hi
  change δ ≤ |X n i - a R|
  rw [compactify hn]
  by_contra! hh
  rw [← Real.dist_eq] at hh
  have hu := hg hh
  rw [recover hr,recover (le_min (by positivity) (Nat.cast_nonneg n)),Real.dist_eq] at hu
  rcases min_choice ((i:ℝ)/n) (n:ℝ) with he|he
  · rw [he] at hu;exact not_lt_of_ge hi hu
  rw [he] at hu
  linarith [(abs_lt.mp hu).2]
end Info.Scale.Score
