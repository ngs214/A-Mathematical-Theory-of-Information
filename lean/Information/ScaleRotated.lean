import Information.ScaleRotationLaw

/-! The exact cyclic-shift construction of comparisons.tex:64–75. -/
noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace Info.Scale.Shift
variable {I : Type} [Fintype I] (p : Law I) (f : I → ℕ) (n : ℕ+)

theorem quantile_ordered : MonotoneOn (fun u => f (quantile p f u)) unitI := by
  intro u hu v hv huv
  have h := (threshold_iff p f hu (f (quantile p f u))).mp le_rfl
  exact (threshold_iff p f hv _).mpr (h.trans huv)

theorem tail_length (k : ℕ) :
    volume {u | u ∈ unitI ∧ k ≤ f (quantile p f u)} =
      ENNReal.ofReal (avg p (wt f k)) := by
  have h : avg p (wt f k) ≤ 1 := by
    rw [avg,← p.total]
    apply sum_le_sum
    intro i _
    unfold wt
    split <;> simp [p.nonneg i]
  have he : {u | u ∈ unitI ∧ k ≤ f (quantile p f u)} =
      Set.Ico (1-avg p (wt f k)) 1 := by
    ext u
    exact ⟨fun ⟨hu,hs⟩ => ⟨(threshold_iff p f hu k).mp hs,hu.2⟩,fun ⟨hl,hh⟩ =>
      have hu : u ∈ unitI := ⟨(sub_nonneg.mpr h).trans hl,hh⟩
      ⟨hu,(threshold_iff p f hu k).mpr hl⟩⟩
  rw [he,volume_Ico,sub_sub_cancel]

theorem grid_marginal : Marginal p (gridLaw p f n) := by
  intro φ
  unfold avg count
  simp only [mul_sum]
  rw [sum_comm]
  have he (j : Fin n) : ∑ w, (gridLaw p f n).p w * φ (w j) = avg p φ :=
    per_label p f n j φ
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact mul_sum _ _ _

variable (A : Chan)
def combine (w : Fin n → A.X → A.Y) (x : A.X × Fin n) := (w x.2 x.1,x.2)

theorem actual_map :
    Realizes (tag A n).W (gridLaw (opt A) size n) (combine n A) := by
  apply realizes_test.mpr
  rintro ⟨x,i⟩ g
  rw [tag_eval,realizes_test.mp (opt_realizes A)]
  exact (per_label (opt A) size n i (fun f => g (f x,i))).symm

theorem actual_count (w : Fin n → A.X → A.Y) (hw : 0 < (gridLaw (opt A) size n).p w) :
    size (combine n A w) ≤ limitSize A n := by
  have he : combine n A w = draw A n (w,0) := by funext x; simp [combine,draw]
  rw [he]
  apply le_trans (draw_bound A n w 0)
  have hq := grid_marginal (opt A) size n
  have hsum : ∑ i, size (w i) = n.val*(a A).val + ∑ k ∈ levels A, tail size w k := by
    apply Nat.cast_injective (R:=ℝ)
    push_cast
    calc
      _ = ∑ i, (((a A).val : ℝ) + ∑ k ∈ levels A, wt size k (w i)) :=
        sum_congr rfl fun i _ => size_sum (marginal_support hq hw i)
      _ = _ := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
        simp only [tail_eq,count]
  rw [hsum]
  exact Nat.add_le_add_left (sum_le_sum (fun k _ => law_tail (opt A) size n hw k)) _

theorem rotated_bound :
    ((b (tag A n)).val : ℝ) - n.val * r A ≤
      ∑ k ∈ levels A, ((⌈tailMean A n k⌉₊ : ℝ) - tailMean A n k) := by
  let N : ℕ+ := ⟨limitSize A n,Nat.add_pos_left (Nat.mul_pos n.pos (a A).pos) _⟩
  have h := of_maps (A:=tag A n) N _ _ (actual_map n A) (actual_count n A)
  have he : ((b (tag A n)).val : ℝ) ≤ (limitSize A n : ℝ) := Nat.cast_le.mpr
    ((upper_iff _ _).mp h)
  unfold limitSize at he
  push_cast at he
  rw [r_tails,sum_sub_distrib]
  linarith

end Info.Scale.Shift
