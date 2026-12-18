import Information.ScaleAverageRanks

/-! Ordered inverse CDF for a finite distribution, including zero masses. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale.Shift
variable {I : Type} [Fintype I]
variable (p : Law I) (f : I → ℕ)

def order := (Rank.sort (fun i => -(f i : ℝ))).ord
def lower (i : I) := ∑ j ∈ univ.filter (fun j => order f j < order f i), p.p j
def upper (i : I) := ∑ j ∈ univ.filter (fun j => order f j ≤ order f i), p.p j

theorem order_mono {i j : I} (h : order f i ≤ order f j) : f i ≤ f j :=
  Nat.cast_le (α:=ℝ) |>.mp (neg_le_neg_iff.mp ((Rank.sort (fun i => -(f i : ℝ))).sorted h))

theorem lower_nn (i : I) : 0 ≤ lower p f i := sum_nonneg fun j _ => p.nonneg j
theorem upper_le (i : I) : upper p f i ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => p.nonneg j)).trans_eq p.total

theorem upper_eq (i : I) : upper p f i = lower p f i + p.p i := by
  unfold upper
  rw [sum_eq_sum_diff_singleton_add (s:=univ.filter (fun j => order f j ≤ order f i)) (mem_filter.mpr ⟨mem_univ i,le_rfl⟩)]
  congr 2
  ext j
  simp [lt_iff_le_and_ne]

theorem disjoint_intervals {i j : I} (h : order f i < order f j) :
    upper p f i ≤ lower p f j := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => p.nonneg k)
  exact fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans_lt h⟩

theorem cell_exists {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∃ i, u ∈ Set.Ico (lower p f i) (upper p f i) := by
  obtain ⟨i,hi⟩ := positive p
  obtain ⟨m,_,hm⟩ := exists_max_image univ (order f) ⟨i,mem_univ i⟩
  have hu1 : upper p f m = 1 := by
    rw [upper,filter_true_of_mem (fun j hj => hm j hj),p.total]
  let C := univ.filter (fun j => u < upper p f j)
  obtain ⟨k,hk,hk'⟩ := exists_min_image C (order f)
    ⟨m,mem_filter.mpr ⟨mem_univ _,hu.2.trans_eq hu1.symm⟩⟩
  refine ⟨k,?_,(mem_filter.mp hk).2⟩
  let S := univ.filter (fun j => order f j < order f k)
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hj'⟩ := exists_max_image S (order f) hs
    have hle : lower p f k ≤ upper p f j :=
      sum_le_sum_of_subset_of_nonneg (fun z hz => mem_filter.mpr ⟨mem_univ _,hj' z hz⟩)
        (fun z _ _ => p.nonneg _)
    exact hle.trans (le_of_not_gt fun h => (not_le_of_gt (mem_filter.mp hj).2)
      (hk' _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · change ∑ j ∈ S, p.p j ≤ u
    simpa [not_nonempty_iff_eq_empty.mp hs] using hu.1

def quantile (u : ℝ) : I :=
  if h : u ∈ Set.Ico (0:ℝ) 1 then Classical.choose (cell_exists p f h)
  else Classical.choose (positive p)

theorem quantile_mem {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    u ∈ Set.Ico (lower p f (quantile p f u)) (upper p f (quantile p f u)) := by
  rw [quantile,dif_pos hu]
  exact Classical.choose_spec (cell_exists p f hu)

theorem quantile_iff {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (i : I) :
    quantile p f u = i ↔ u ∈ Set.Ico (lower p f i) (upper p f i) := by
  have hq := quantile_mem p f hu
  constructor
  · rintro rfl
    exact hq
  · intro hi
    apply (order f).injective
    rcases lt_trichotomy (order f (quantile p f u)) (order f i) with h|h|h
    · exact (not_le_of_gt hq.2 ((disjoint_intervals p f h).trans hi.1)).elim
    · exact h
    · exact (not_le_of_gt hi.2 ((disjoint_intervals p f h).trans hq.1)).elim

theorem threshold_iff {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (k : ℕ) :
    k ≤ f (quantile p f u) ↔ 1 - avg p (wt f k) ≤ u := by
  have hq := quantile_mem p f hu
  have he : 1 - avg p (wt f k) = ∑ j ∈ univ.filter (fun j => f j < k), p.p j := by
    rw [sub_eq_iff_eq_add,← p.total]
    simpa [sum_filter,avg,wt,mul_ite] using
      (sum_filter_add_sum_filter_not univ (fun j => f j < k) p.p).symm
  rw [he]
  constructor
  · intro hk
    apply le_trans _ hq.1
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => p.nonneg _)
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun h =>
      (not_le_of_gt (mem_filter.mp hj).2) (hk.trans (order_mono f h))⟩
  · intro hk
    by_contra! hh
    have he' : upper p f (quantile p f u) ≤ ∑ j ∈ univ.filter (fun j => f j < k), p.p j :=
      sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ _,
        (order_mono f (mem_filter.mp hj).2).trans_lt hh⟩) (fun j _ _ => p.nonneg _)
    exact not_le_of_gt hq.2 (he'.trans hk)

end Info.Scale.Shift
