import Information.RankExistence

/-! Decision values computed directly as sums of column utilities.
    All real payoff matrices are allowed. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U]

def column (A : Exp X) (y : A.Y) (i : X) := (A.W i).p y

def scoreCol (F : X → U → ℝ) (v : X → ℝ) := peak fun u => ∑ i, F i u * v i

def payoff (A : Exp X) (F : X → U → ℝ) := ∑ y, scoreCol F (column A y)

lemma payoff_value (A : Exp X) (F : X → U → ℝ) : payoff A F = Bayes.value A.W F := by
  apply le_antisymm
  · choose d hd using fun y => at_peak (fun u => ∑ i, F i u * column A y i)
    apply le_trans _ (le_peak _ d)
    unfold groupOut
    rw [dot_map,dot,sum_comm]
    exact sum_le_sum fun y _ => (hd y).le
  · apply peak_le
    intro d
    unfold groupOut
    rw [dot_map,dot,sum_comm]
    exact sum_le_sum fun y _ => le_peak (fun u => ∑ i, F i u * column A y i) (d y)

lemma payoff_mono [Nonempty X] {A B : Exp X} (h : dom A B) (F : X → U → ℝ) :
    payoff B F ≤ payoff A F := by
  rw [payoff_value,payoff_value]
  apply peak_le
  intro d
  apply achieves A.W
  apply h.trans
  refine ⟨fun z => Info.Law.pure (d z),fun i _ u => ?_⟩
  simp [groupOut,Info.Law.map,Info.Law.pure,mul_ite]

lemma dom_of_payoff [Nonempty X] {A B : Exp X}
    (h : ∀ (U : Type) [Fintype U] [Nonempty U] (F : X → U → ℝ), payoff B F ≤ payoff A F) :
    dom A B := by
  apply (comparison A.W B.W).2.2.2.mp
  intro U fu nu D
  rw [← payoff_value,← payoff_value]
  exact h _ _

lemma iso_of_payoff [Nonempty X] {A B : Exp X}
    (h : ∀ (U : Type) [Fintype U] [Nonempty U] (F : X → U → ℝ), payoff A F = payoff B F) :
    iso A B :=
  ⟨dom_of_payoff fun U _ _ F => (h U F).ge,dom_of_payoff fun U _ _ F => (h U F).le⟩

lemma sparse_score (F : X → U → ℝ) (v : X → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : {i | 0 < v i}.Subsingleton) : scoreCol F v = ∑ i, peak (F i) * v i := by
  apply le_antisymm
  · exact peak_le _ fun u => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (le_peak _ _) (hv i)
  · by_cases h : ∃ i, 0 < v i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨u,hu⟩ := at_peak (F i)
      apply le_trans _ (le_peak _ u)
      refine sum_le_sum fun j _ => ?_
      rcases (hv j).eq_or_lt with hj|hj
      · simp [← hj]
      rw [show j = i from hs hj hi,hu]
    · have hz (i : X) : v i = 0 :=
        le_antisymm (le_of_not_gt (fun hi => h ⟨i,hi⟩)) (hv i)
      apply le_trans _ (le_peak _ (Classical.arbitrary U))
      simp [hz]

lemma spine_payoff {A : Exp X} {y : A.Y} (h : spine A y) (F : X → U → ℝ) :
    payoff A F = scoreCol F (column A y) + ∑ i, peak (F i) * (1 - column A y i) := by
  rw [payoff,← add_sum_erase _ _ (mem_univ y)]
  congr 1
  calc
    _ = ∑ z ∈ univ.erase y, ∑ i, peak (F i) * column A z i := by
      exact sum_congr rfl fun z hz => sparse_score F _
        (fun i => (A.W i).nonneg _) (h.2 z (mem_erase.mp hz).1.symm)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,sum_erase_eq_sub (mem_univ y)]
      simp [column,Info.Law.total]

def reweight (F : X → U → ℝ) (x : X → ℝ) (i : X) (u : U) := F i u * x i

lemma product_payoff (A B : Exp X) (F : X → U → ℝ) :
    payoff (joinE A B) F = ∑ y, payoff B (reweight F (column A y)) := by
  simp only [payoff,joinE,Bayes.prod,Fintype.sum_prod_type,column,Info.Law.prod,scoreCol,
    reweight,mul_assoc]

lemma spine_product_diff {A : Exp X} {y : A.Y} (h : spine A y) (B C : Exp X) (F : X → U → ℝ) :
    payoff (joinE A B) F - payoff (joinE A C) F =
    payoff B (reweight F (column A y)) - payoff C (reweight F (column A y)) := by
  rw [product_payoff,product_payoff,← sum_sub_distrib]
  apply sum_eq_single_of_mem y (mem_univ _)
  intro z _ hz
  have aux (D : Exp X) :
      payoff D (reweight F (column A z)) = ∑ i, peak (F i) * column A z i := by
    calc
      _ = ∑ d, ∑ i, peak (F i) * (column A z i * column D d i) := by
        refine sum_congr rfl fun d _ => ?_
        have eq : scoreCol (reweight F (column A z)) (column D d) =
            scoreCol F (fun i => column A z i * column D d i) := by
          simp only [scoreCol,reweight,mul_assoc]
        rw [eq]
        exact sparse_score F _ (fun i => mul_nonneg ((A.W i).nonneg _) ((D.W i).nonneg _))
          (fun i hi j hj => h.2 _ hz.symm
            (pos_of_mul_pos_left hi ((D.W i).nonneg _)) (pos_of_mul_pos_left hj ((D.W j).nonneg _)))
      _ = _ := by
        rw [sum_comm]
        simp [column,← mul_sum,Info.Law.total]
  rw [aux,aux,sub_self]

theorem spine_order [Nonempty X] {A : Exp X} {y : A.Y} (h : spine A y) : cancelsOrder A := by
  intro B C hbc
  apply dom_of_payoff
  intro U _ _ F
  let G : X → U → ℝ := fun i u => F i u / column A y i
  have he : reweight G (column A y) = F := by
    funext i u
    exact div_mul_cancel₀ _ (h.1 i).ne'
  have hh := sub_nonneg.mpr (payoff_mono hbc G)
  rw [spine_product_diff h B C,he] at hh
  exact sub_nonneg.mp hh

end Info.Rank
