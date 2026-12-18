import Information.RankProjection

/-! T5 at infinite order. Realizations on both sides may have different output
    alphabets. Only the common background term is cancelled. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

def cube (η : ℝ) (a : X → ℝ) :=
  ∀ i, 1/2 - η < a i ∧ a i < 1/2 + η

omit [Fintype X] in
lemma cube_mark {η : ℝ} (hη : η < 1/2) {a : X → ℝ} (ha : cube η a) (i : X) :
    0 < a i ∧ a i < 1 := by
  obtain ⟨l,r⟩ := ha i
  constructor <;> linarith

def mark (v : X → ℝ) (t ε : ℝ) := fun i => 1/2 + ε * (v i - t)

lemma small_mark {η : ℝ} (hη : 0 < η) (v : X → ℝ) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ cube η (mark v t ε) := by
  let S := univ.image (fun i => η / (|v i - t| + 1))
  obtain ⟨ε,he,hs⟩ := small_pos S
  refine ⟨ε,he,fun i => ?_⟩
  have hw : ε < η / (|v i - t| + 1) :=
    hs _ (mem_image_of_mem _ (mem_univ i)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hw
  have h : |ε * (v i - t)| < η := by
    rw [abs_mul, abs_of_pos he]
    linarith
  rw [abs_lt] at h
  unfold mark
  constructor <;> linarith

variable (p : Law X) (K : Channel X Y)

lemma total_mass : ∑ y, mass p.mass K y = 1 := by
  unfold mass
  rw [sum_comm]
  simp [← mul_sum, Info.Law.total, p.total]

lemma posterior_total (y : Y) (hy : mass p.mass K y ≠ 0) :
    ∑ i, posterior p.mass K y i = 1 := by
  unfold posterior
  rw [← sum_div]
  exact div_self hy

lemma value_const (c : ℝ) : value p K (fun _ => c) = c := by
  rw [value, ← sum_mul, total_mass, one_mul]

def binarySuccess (a : X → ℝ) :=
  value p K fun w => max (proj a w) (1 - proj a w)

lemma binarySuccess_eq (a : X → ℝ) : binarySuccess p K a =
    ∑ y, max (∑ i, p i * (K i).p y * a i) (∑ i, p i * (K i).p y * (1-a i)) := by
  refine sum_congr rfl fun y _ => ?_
  have hm : mass p.mass K y * proj a (posterior p.mass K y) = ∑ i, p i * (K i).p y * a i := by
    rw [proj, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm (a i), ← mul_assoc, mass_post (source_nn p)]
  rw [mul_max_of_nonneg _ _ (mass_nn (source_nn p) K y), mul_sub, hm, mul_one]
  simp [mul_sub, sum_sub_distrib, mass]

lemma binarySuccess_pos (a : X → ℝ) : 0 < binarySuccess p K a := by
  have h : value p K (fun _ => 1/2) ≤ binarySuccess p K a := by
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mass_nn (source_nn p) K y)
    exact le_max_iff.mpr (by rcases le_total (1/2) (proj a (posterior p.mass K y)) with e|e
                             · exact Or.inl e
                             · exact Or.inr (by linarith))
  rw [value_const] at h
  exact lt_of_lt_of_le (by norm_num) h

lemma proj_mark (v w : X → ℝ) (t ε : ℝ) (hw : ∑ x, w x = 1) :
    proj (mark v t ε) w = 1/2 + ε * (proj v w - t) := by
  simp only [proj, mark, add_mul, mul_assoc, sub_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hw, mul_one]

lemma success_mark (v : X → ℝ) (t ε : ℝ) (hε : 0 < ε) :
    binarySuccess p K (mark v t ε) = 1/2 + ε * projValue p K v t := by
  calc
    _ = value p K (fun w => 1/2 + ε * |proj v w - t|) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : mass p.mass K y = 0
      · simp [h]
      dsimp only
      rw [proj_mark _ _ _ _ (posterior_total p K y h)]
      have hx := mul_nonneg hε.le (abs_nonneg (proj v (posterior p.mass K y) - t))
      rcases le_total (proj v (posterior p.mass K y)) t with e|e
      · rw [abs_of_nonpos (sub_nonpos.mpr e)] at *
        rw [max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr e)] at *
        rw [max_eq_left (by linarith)]
    _ = _ := by
      simp only [value, mul_add, sum_add_distrib, ← sum_mul, total_mass, one_mul,
        projValue, mul_sum]
      congr 1
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _

def gainInf (B : Channel X U) (a : X → ℝ) :=
  -logb 2 (binarySuccess p B a) - -logb 2 (binarySuccess p K a)

theorem binary_inf (W : Channel X Z) (B : Channel X U) {η : ℝ} (hη : 0 < η) :
    Equivalent Set.univ K W ↔ ∀ a, cube η a → gainInf p K B a = gainInf p W B a := by
  constructor
  · intro h a _
    simp only [gainInf, binarySuccess, value_invariant p K W h]
  · intro h
    apply (experiment_recovery p K W).mpr
    apply projected_recovery
    intro v t
    obtain ⟨ε,hε,hm⟩ := small_mark hη v t
    have he := h _ hm
    simp only [gainInf, sub_right_inj, neg_inj] at he
    have h1 : binarySuccess p K (mark v t ε) = binarySuccess p W (mark v t ε) := by
      rw [← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (binarySuccess_pos p K _),
        he, rpow_logb (by norm_num) (by norm_num) (binarySuccess_pos p W _)]
    rw [success_mark _ _ _ _ _ hε, success_mark _ _ _ _ _ hε, add_right_inj] at h1
    exact mul_left_cancel₀ hε.ne' h1

end Info.Rank
