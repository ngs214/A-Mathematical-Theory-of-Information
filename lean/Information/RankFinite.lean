import Information.RankEntropy

/-! T5, every fixed positive finite order, on any nonempty open set of
    interior marks. The background term cancels before testing. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology ContDiff
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
variable (p : Law X) (K : Channel X Y)

lemma posterior_simplex (y : Y) (h : mass p.mass K y ≠ 0) :
    simplex (posterior p.mass K y) :=
  ⟨fun i => div_nonneg (mul_nonneg (source_nn p _) ((K i).nonneg _)) (mass_nn (source_nn p) K y),
    posterior_total p K y h⟩

def suppPost := (univ.image (posterior p.mass K)).filter simplex

lemma suppPost_mem (y : Y) (h : mass p.mass K y ≠ 0) : posterior p.mass K y ∈ suppPost p K :=
  mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),posterior_simplex p K y h⟩

lemma outside_supp (u : X → ℝ) (hs : u ∉ suppPost p K) : posteriorLaw p K u = 0 := by
  refine sum_eq_zero fun y _ => ?_
  split
  · rename_i h
    exact by_contra fun e => hs (h ▸ suppPost_mem p K y e)
  · rfl

lemma value_on (S : Finset (X → ℝ)) (hs : suppPost p K ⊆ S) (f : (X → ℝ) → ℝ) :
    value p K f = ∑ w ∈ S, posteriorLaw p K w * f w := by
  simp only [posteriorLaw, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : mass p.mass K y = 0
  · simp [e]
  simp [hs (suppPost_mem p K y e)]

lemma ridge_recovery (W : Channel X Z) {O : Set (X → ℝ)} (ho : openMarks O)
    {f : ℝ → ℝ} (hf : SmoothNP f)
    (he : ∀ a ∈ O, value p K (fun w => f (proj a w)) = value p W (fun w => f (proj a w))) :
    Equivalent Set.univ K W := by
  apply (experiment_recovery p K W).mpr
  funext u
  let S := suppPost p K ∪ suppPost p W
  have hK : suppPost p K ⊆ S := subset_union_left
  have hW : suppPost p W ⊆ S := subset_union_right
  by_cases hu : u ∈ S
  · have hs : ∀ w ∈ S, simplex w := by
      intro w hw
      rcases mem_union.mp hw with h|h <;> exact (mem_filter.mp h).2
    apply sub_eq_zero.mp
    refine ridge_zero hf ho u (hs u hu) (S.erase u) (by simp)
      (fun w h => hs w (mem_erase.mp h).2) (fun w => posteriorLaw p K w - posteriorLaw p W w) ?_
    intro a ha
    rw [insert_erase hu]
    simp only [sub_mul, sum_sub_distrib]
    rw [← value_on p K S hK (fun w => f (proj a w)), ← value_on p W S hW (fun w => f (proj a w)),
      he a ha, sub_self]
  rw [outside_supp p K u (fun h => hu (hK h)), outside_supp p W u (fun h => hu (hW h))]

def binaryFinite (q : ℝ) (a : X → ℝ) :=
  if q = 1 then value p K (fun w => binaryH (proj a w))
  else logb 2 (value p K (fun w => powerProfile q (proj a w))) / (1/q-1)

def gainFinite (B : Channel X U) (q : ℝ) (a : X → ℝ) :=
  binaryFinite p B q a - binaryFinite p K q a

lemma profile_value_pos (q : ℝ) {a : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) :
    0 < value p K (fun w => powerProfile q (proj a w)) := by
  have pos (y : Y) (hy : mass p.mass K y ≠ 0) :
      0 < powerProfile q (proj a (posterior p.mass K y)) := by
    have h := proj_in ha (posterior_simplex p K y hy)
    have h0 := h.1
    have h1 := sub_pos.mpr h.2
    unfold powerProfile
    positivity
  have hm : ∃ y, mass p.mass K y ≠ 0 := by
    by_contra! h
    have h1 := total_mass p K
    simp [h] at h1
  obtain ⟨y,hy⟩ := hm
  refine sum_pos' (fun i _ => ?_)
    ⟨y,mem_univ _,mul_pos (lt_of_le_of_ne (mass_nn (source_nn p) _ _) hy.symm) (pos y hy)⟩
  by_cases hi : mass p.mass K i = 0
  · simp [hi]
  exact mul_nonneg (mass_nn (source_nn p) _ _) (pos i hi).le

theorem binary_open (W : Channel X Z) (B : Channel X U) {q : ℝ} (hq : 0 < q)
    {O : Set (X → ℝ)} (ho : openMarks O) :
    Equivalent Set.univ K W ↔ ∀ a ∈ O, gainFinite p K B q a = gainFinite p W B q a := by
  constructor
  · intro h a _
    simp only [gainFinite,binaryFinite,value_invariant p K W h]
  · intro h
    by_cases eq : q = 1
    · apply ridge_recovery p K W ho binaryH_nonpoly
      intro a ha
      simpa [gainFinite,binaryFinite,eq] using h a ha
    · apply ridge_recovery p K W ho (power_nonpoly hq eq)
      intro a ha
      have he := h a ha
      have hz : 1/q-1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hq.ne').mp (Ne.symm eq))
      simp only [gainFinite, binaryFinite, if_neg eq, sub_right_inj, div_left_inj' hz] at he
      rw [← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
          (profile_value_pos p K q (ho.2.2 a ha)), he,
        rpow_logb (by norm_num) (by norm_num) (profile_value_pos p W q (ho.2.2 a ha))]

lemma cube_open {η : ℝ} (hη : 0 < η) (hη' : η < 1/2) :
    openMarks {a : X → ℝ | cube η a} := by
  refine ⟨?_,⟨fun _ => 1/2, fun _ => by constructor <;> linarith⟩,fun _ ha => cube_mark hη' ha⟩
  rw [show {a : X → ℝ | cube η a} =
      ⋂ i, {a : X → ℝ | a i ∈ Set.Ioo (1/2-η) (1/2+η)} by ext; simp [cube, Set.mem_Ioo]]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

theorem binary_finite (W : Channel X Z) (B : Channel X U) {q η : ℝ} (hq : 0 < q)
    (hη : 0 < η) (hη' : η < 1/2) :
    Equivalent Set.univ K W ↔ ∀ a, cube η a → gainFinite p K B q a = gainFinite p W B q a :=
  binary_open p K W B hq (cube_open hη hη')

end Info.Rank
