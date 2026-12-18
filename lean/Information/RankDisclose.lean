import Information.RankDecision

/-! T7(iii). Disclosure experiments and their multiplicative reciprocals. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X]

def validA (a : X → ℝ) := ∀ i, 0 < a i ∧ a i ≤ 1

def disclose (a : X → ℝ) (ha : validA a) : Exp X :=
  ⟨Option X,fun i =>
    ⟨fun z => if z = none then a i else if z = some i then 1 - a i else 0,
     fun z => by dsimp only; split; exact (ha i).1.le; split; exact sub_nonneg.mpr (ha i).2; exact le_rfl,
     by rw [Fintype.sum_option]; simp⟩⟩

def isJ (A : Exp X) := ∃ a, ∃ ha : validA a, iso A (disclose a ha)
def hasInverse (A : Exp X) := ∃ Z, ∃ s : ℝ, ∃ hs : 0 < s ∧ s ≤ 1,
  iso (joinE A Z) (disclose (fun _ => s) (fun _ => hs))

lemma disclose_spine (a : X → ℝ) (ha : validA a) : spine (disclose a ha) none := by
  refine ⟨fun i => (ha i).1,fun z hz i hi j hj => ?_⟩
  have h (x : X) (hx : x ∈ branch (disclose a ha).W z) : z = some x := by
    by_contra hn
    simp [branch,disclose,hz.symm,hn] at hx
  exact Option.some.inj ((h i hi).symm.trans (h j hj))

omit [Fintype X] in
lemma product_spine {A B : Exp X} {y : A.Y} {z : B.Y} (h : spine A y) (k : spine B z) :
    spine (joinE A B) (y,z) := by
  refine ⟨fun i => mul_pos (h.1 i) (k.1 i),?_⟩
  rintro ⟨u,v⟩ huv i hi j hj
  by_cases hn : y = u
  · have hn' : z ≠ v := fun e => huv (Prod.ext hn e)
    exact k.2 v hn' (pos_of_mul_pos_right hi ((A.W i).nonneg _))
      (pos_of_mul_pos_right hj ((A.W j).nonneg _))
  · exact h.2 u hn (pos_of_mul_pos_left hi ((B.W i).nonneg _))
      (pos_of_mul_pos_left hj ((B.W j).nonneg _))

omit [Fintype X] in
lemma valid_column {A : Exp X} {y : A.Y} (h : spine A y) : validA (column A y) := by
  intro i
  exact ⟨h.1 i,(single_le_sum (s:=univ) (f:=(A.W i).p)
    (fun _ _ => (A.W i).nonneg _) (mem_univ y)).trans_eq (A.W i).total⟩

variable [Nonempty X]

lemma spine_equiv {A : Exp X} {y : A.Y} (h : spine A y) {a : X → ℝ}
    (ha : validA a) (he : column A y = a) : iso A (disclose a ha) := by
  apply iso_of_payoff
  intro U _ _ F
  rw [spine_payoff h,spine_payoff (disclose_spine a ha),he]
  rfl

lemma spine_isJ {A : Exp X} {y : A.Y} (h : spine A y) : isJ A :=
  ⟨_,valid_column h,spine_equiv h _ rfl⟩

lemma disclose_mul (a b : X → ℝ) (ha : validA a) (hb : validA b) :
    iso (joinE (disclose a ha) (disclose b hb))
      (disclose (fun i => a i * b i) (fun i =>
        ⟨mul_pos (ha i).1 (hb i).1,(mul_le_of_le_one_right (ha i).1.le (hb i).2).trans (ha i).2⟩)) :=
  spine_equiv (product_spine (disclose_spine a ha) (disclose_spine b hb)) _ rfl

lemma J_inverse {A : Exp X} (h : isJ A) : hasInverse A := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨i,_,hi⟩ := exists_min_image univ a univ_nonempty
  let b : X → ℝ := fun j => a i / a j
  have hb : validA b := fun j =>
    ⟨div_pos (ha i).1 (ha j).1,(div_le_one (ha j).1).mpr (hi _ (mem_univ j))⟩
  refine ⟨disclose b hb,a i,ha i,Equivalent.trans (join_iso' _ he)
    (spine_equiv (product_spine (disclose_spine a ha) (disclose_spine b hb)) _ ?_)⟩
  funext j
  exact mul_div_cancel₀ _ (ha j).1.ne'

lemma inverse_order {A : Exp X} (h : hasInverse A) : cancelsOrder A := by
  obtain ⟨Z,s,hs,he⟩ := h
  exact inverse_cancels he (spine_order (disclose_spine _ _))

variable [Nontrivial X]
omit [Nonempty X] in
lemma J_singleton {A : Exp X} (h : isJ A) : uniqueExist A := by
  have ho := inverse_order (J_inverse h)
  obtain ⟨a,ha,he⟩ := h
  exact (singleton_iff _).mpr ⟨factors_transfer he
    (forest_factors _ (spine_forest (disclose_spine _ _))),
    (unique_iff _).mpr (order_implies_eq _ ho)⟩

omit [Nonempty X] in
lemma singleton_J {A : Exp X} (h : uniqueExist A) : isJ A := by
  obtain ⟨he,hu⟩ := (singleton_iff A).mp h
  obtain ⟨y,hy⟩ := preserves_positive (merged_iso A).2 ((uniqueness A).mp hu)
  have hs := forest_spine (factors_forest (merged_reduced A)
    (factors_transfer (merged_iso A) he)) y hy
  obtain ⟨a,ha,hj⟩ := spine_isJ hs
  exact ⟨a,ha,(merged_iso A).symm.trans hj⟩

end Info.Rank
