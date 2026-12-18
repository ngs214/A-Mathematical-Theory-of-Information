import Information.ScaleRotation

noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace Info.Scale.Shift
variable {I : Type} [Fintype I]
variable (p : Law I) (f : I → ℕ) (n : ℕ+)

def vector (u : ℝ) (j : Fin n) := quantile p f (sample u j)
def cell (w : Fin n → I) := {u | u ∈ unitI ∧ vector p f n u = w}
def fiber (j : Fin n) (i : I) := {u | u ∈ unitI ∧ vector p f n u j = i}

theorem vector_formula (u : ℝ) (hu : u ∈ unitI) (j : Fin n) :
    vector p f n u j = quantile p f (Int.fract (u + (j.val:ℝ)/n.val)) :=
  congrArg (quantile p f) (rotate_fract (shift_mem j) hu)

theorem fiber_eq (j : Fin n) (i : I) :
    fiber p f n j i = strip (shift j) (lower p f i) (upper p f i) := by
  ext u
  by_cases hu : u ∈ unitI
  · exact and_congr_right fun _ => quantile_iff p f (rotate_mem (shift_mem j) hu) i
  · simp only [fiber,strip,Set.mem_setOf_eq,hu,false_and]

theorem fiber_volume (j : Fin n) (i : I) : volume (fiber p f n j i) = ENNReal.ofReal (p.p i) := by
  have h : lower p f i ≤ upper p f i := by rw [upper_eq];exact le_add_of_nonneg_right (p.nonneg _)
  rw [fiber_eq,strip_volume (shift_mem j) (lower_nn p f i) h (upper_le p f i),
    upper_eq,add_sub_cancel_left]

theorem fiber_measurable (j : Fin n) (i : I) : MeasurableSet (fiber p f n j i) := by
  rw [fiber_eq,strip_formula (shift_mem j) (lower_nn p f i) (upper_le p f i)]
  exact measurableSet_Ico.union measurableSet_Ico

theorem cell_measurable (w : Fin n → I) : MeasurableSet (cell p f n w) := by
  have he : cell p f n w = unitI ∩ ⋂ j, fiber p f n j (w j) := by
    ext u
    simp only [cell,fiber,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun ⟨hu,h⟩ => ⟨hu,fun j => ⟨hu,congrFun h j⟩⟩,
      fun ⟨hu,h⟩ => ⟨hu,funext fun j => (h j).2⟩⟩
  rw [he]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun j => fiber_measurable p f n j _)

theorem cell_sum (S : Finset (Fin n → I)) :
    ∑ w ∈ S, (volume (cell p f n w)).toReal =
      (volume {u | u ∈ unitI ∧ vector p f n u ∈ S}).toReal := by
  have h : {u | u ∈ unitI ∧ vector p f n u ∈ S} = ⋃ w ∈ S, cell p f n w := by
    ext u
    simp [cell]
  have hdis : (S : Set (Fin n → I)).PairwiseDisjoint (cell p f n) := by
    intro w _ v _ hv
    exact Set.disjoint_left.mpr fun _ hw h => hv (hw.2.symm.trans h.2)
  have hm (w : Fin n → I) (_ : w ∈ S) : volume (cell p f n w) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (show cell p f n w ⊆ unitI from fun _ h => h.1))
    simp [unitI]
  rw [h,measure_biUnion_finset hdis (fun w _ => cell_measurable p f n w),ENNReal.toReal_sum hm]

def gridLaw : Law (Fin n → I) where
  p w := (volume (cell p f n w)).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [cell_sum]
    simp only [mem_univ,and_true,Set.setOf_mem_eq]
    simp [unitI]

theorem law_label (j : Fin n) (i : I) :
    ∑ w ∈ univ.filter (fun w => w j = i), (gridLaw p f n).p w = p.p i := by
  unfold gridLaw
  dsimp
  rw [cell_sum]
  simp only [mem_filter,mem_univ,true_and]
  exact (congrArg ENNReal.toReal (fiber_volume p f n j i)).trans (ENNReal.toReal_ofReal (p.nonneg i))

theorem per_label (j : Fin n) (g : I → ℝ) :
    avg (gridLaw p f n) (fun w => g (w j)) = avg p g := by
  unfold avg
  symm
  calc
    _ = ∑ i, ∑ w, (if w j = i then (gridLaw p f n).p w else 0)*g i := by
      apply sum_congr rfl
      intro i _
      rw [← law_label p f n j i,sum_filter,sum_mul]
    _ = _ := by rw [sum_comm];simp [ite_mul]

theorem grid_tail {u : ℝ} (hu : u ∈ unitI) (k : ℕ) :
    tail f (vector p f n u) k ≤ ⌈(n.val:ℝ)*avg p (wt f k)⌉₊ := by
  have h := grid_count n hu (1 - avg p (wt f k))
  rw [sub_sub_cancel] at h
  simp only [tail,vector,sample, fun i : Fin n => threshold_iff p f (rotate_mem (shift_mem i) hu) k]
  exact h

theorem law_tail {w : Fin n → I} (hw : 0 < (gridLaw p f n).p w) (k : ℕ) :
    tail f w k ≤ ⌈(n.val:ℝ)*avg p (wt f k)⌉₊ := by
  have h : (cell p f n w).Nonempty := by
    by_contra he
    simp [gridLaw,Set.not_nonempty_iff_eq_empty.mp he] at hw
  obtain ⟨u,hu,hv⟩ := h
  rw [← hv]
  exact grid_tail p f n hu k

end Info.Scale.Shift
