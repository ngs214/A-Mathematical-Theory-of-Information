import Information.RankDecline
import Information.RankRetain

/-! One-sided mark tests and conditional mark tests. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
variable (p : Law X) (K : Channel X Y)

theorem small_quotient (c : X → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∀ i, 1/2 + ε * (c i / p i) ∈ Set.Ioo (0:ℝ) 1) ∧
    binarySuccess p K (fun i => 1/2 + ε * (c i / p i)) =
      1/2 + ε * (∑ y, |∑ i, c i * (K i).p y|) := by
  let v := fun i => c i / p i
  obtain ⟨ε₀,hε₀,hm⟩ := small_mark (by norm_num : (0:ℝ)<1/4) v 0
  refine ⟨ε₀,hε₀,fun ε hε he => ⟨fun i => ?_,?_⟩⟩
  · have h := cube_mark (by norm_num : (1:ℝ)/4<1/2) hm i
    simp only [mark,sub_zero,v] at h
    rcases le_total (c i / p i) 0 with e|e
    · exact ⟨by linarith [mul_le_mul_of_nonpos_right he e],by linarith [mul_nonpos_of_nonneg_of_nonpos hε.le e]⟩
    exact ⟨by linarith [mul_nonneg hε.le e],by linarith [mul_le_mul_of_nonneg_right he e]⟩
  · have hs := success_mark p K v 0 ε hε
    unfold mark at hs
    simp only [sub_zero,v] at hs
    rw [hs]
    congr 2
    refine sum_congr rfl fun y _ => ?_
    dsimp only
    rw [sub_zero]
    nth_rw 1 [← abs_of_nonneg (mass_nn (source_nn p) K y)]
    rw [← abs_mul]
    congr 1
    rw [proj,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,mass_post (source_nn p),← mul_assoc,div_mul_cancel₀ _ (p.pos i).ne']

def upperMarks (X : Type) := {a : X → ℝ | ∀ i, a i ∈ Set.Ioo (1/2:ℝ) 1}

theorem upper_open : openMarks (upperMarks X) := by
  refine ⟨?_,⟨fun _ => 3/4, fun _ => by constructor <;> norm_num⟩,fun a ha i => ?_⟩
  · rw [show upperMarks X =
      ⋂ i, {a : X → ℝ | a i ∈ Set.Ioo (1/2:ℝ) 1} by ext; simp [upperMarks]]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  · exact ⟨lt_trans (by norm_num) (ha i).1,(ha i).2⟩

theorem upper_finite (W : Channel X Z) (B : Channel X T) {q : ℝ} (hq : 0 < q) :
    Equivalent Set.univ K W ↔ ∀ a ∈ upperMarks X, gainFinite p K B q a = gainFinite p W B q a :=
  binary_open p K W B hq upper_open

theorem same_guess {a : X → ℝ} (ha : ∀ i, 1/2 ≤ a i) :
    binarySuccess p K a = proj a p.mass := by
  rw [binarySuccess_eq,← mean_proj p K a]
  refine sum_congr rfl fun y _ => ?_
  rw [max_eq_left,proj,mul_sum]
  · exact sum_congr rfl fun i _ => by rw [mul_left_comm,mass_post (source_nn p),mul_comm]
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [ha i])
      (mul_nonneg (source_nn p _) ((K i).nonneg _))

def branchPrior (y : Y) (h : 0 < mass p.mass K y) : Law (branch K y) where
  mass i := posterior p.mass K y i.1
  pos i := div_pos (mul_pos (p.pos _) i.2) h
  total := by
    have he := posterior_total p K y h.ne'
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ branch K y)
      (posterior p.mass K y)] at he
    have hz (i : {i // i ∉ branch K y}) : posterior p.mass K y i = 0 := by
      have hx : ¬ 0 < (K i).p y := i.2
      simp [posterior,le_antisymm (le_of_not_gt hx) ((K i).nonneg _)]
    simpa only [hz,sum_const_zero,add_zero] using he

theorem retain_tests (W : Y → Channel X Z) (V : Y → Channel X T) :
    (retains K W V ∧ retains K V W) ↔
    ∀ y, 0 < mass p.mass K y → Equivalent Set.univ
      (fun i : branch K y => W y i.1) (fun i : branch K y => V y i.1) := by
  rw [retaining_iff,retaining_iff,← forall_and]
  refine forall_congr' fun y => ?_
  change Equivalent (branch K y) (W y) (V y) ↔ _
  refine ⟨fun h _ => (restrict_equiv _ _ _).mp h,fun h => ?_⟩
  by_cases h' : 0 < mass p.mass K y
  · exact (restrict_equiv _ _ _).mpr (h h')
  obtain ⟨x⟩ := p.nonempty
  have hem (i : X) (hi : i ∈ branch K y) : False := h' (sum_pos'
    (fun j _ => mul_nonneg (source_nn p _) ((K j).nonneg _))
    ⟨i,mem_univ _,mul_pos (p.pos i) hi⟩)
  exact ⟨⟨fun _ => V y x,fun i hi => (hem i hi).elim⟩,⟨fun _ => W y x,fun i hi => (hem i hi).elim⟩⟩

theorem branch_binary (W : Y → Channel X Z) (V : Y → Channel X T) {η q : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) (hq : 0 < q) :
    (retains K W V ∧ retains K V W) ↔
    ∀ y (h : 0 < mass p.mass K y), ∀ a, cube η a →
      gainFinite (branchPrior p K y h) (fun i => W y i.1) (fun _ => Info.Law.pure ()) q a =
      gainFinite (branchPrior p K y h) (fun i => V y i.1) (fun _ => Info.Law.pure ()) q a := by
  rw [retain_tests p K W V]
  exact forall_congr' fun y => forall_congr' fun h => binary_finite _ _ _ _ hq hη hη'

theorem branch_binary_inf (W : Y → Channel X Z) (V : Y → Channel X T) {η : ℝ} (hη : 0 < η) :
    (retains K W V ∧ retains K V W) ↔
    ∀ y (h : 0 < mass p.mass K y), ∀ a, cube η a →
      gainInf (branchPrior p K y h) (fun i => W y i.1) (fun _ => Info.Law.pure ()) a =
      gainInf (branchPrior p K y h) (fun i => V y i.1) (fun _ => Info.Law.pure ()) a := by
  rw [retain_tests p K W V]
  exact forall_congr' fun y => forall_congr' fun h => binary_inf _ _ _ _ hη

theorem opposite_value (v : X → ℝ) (t : ℝ) :
    value p K (fun w => max (proj (fun i => v i - t) w) (proj (fun i => t - v i) w)) =
    projValue p K v t ∧
    value p K (fun w => max (proj (fun i => t - v i) w) (proj (fun i => v i - t) w)) =
    projValue p K v t := by
  have he : value p K (fun w => max (proj (fun i => v i - t) w) (proj (fun i => t - v i) w)) =
      projValue p K v t := by
    refine sum_congr rfl fun y _ => ?_
    by_cases h : mass p.mass K y = 0
    · simp [h]
    simp only [proj,sub_mul,sum_sub_distrib,← mul_sum,posterior_total p K y h,mul_one,
      abs_eq_max_neg,neg_sub]
  exact ⟨he,by simpa only [max_comm] using he⟩

end Info.Rank
