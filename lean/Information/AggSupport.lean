import Information.AggRecovery
noncomputable section
namespace Info.Agg
open Rank Real
open scoped Classical
variable {Ω A Y Z : Type} [Fintype Ω]
variable (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W)

def zeroExtend (j : Row X (f ∘ W) (imageY W f y)) :=
  ∑ i : Row X W y, if inc X W f y i = j then post p X W y i else 0

theorem zeroExtend_nonneg (j : Row X (f ∘ W) (imageY W f y)) :
    0 ≤ zeroExtend p X W f y j := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact ((post p X W y).pos i).le
  · exact le_rfl

theorem zeroExtend_one : ∑ j, zeroExtend p X W f y j = 1 := by
  unfold zeroExtend
  rw [Finset.sum_comm]
  simp [(post p X W y).total]

theorem zeroExtend_at (i : Row X W y) :
    zeroExtend p X W f y (inc X W f y i) = post p X W y i := by
  simp [zeroExtend,(inc_inj X W f y).eq_iff]

def jobs : Jobs := Finset.univ.toList.map fun j =>
  ⟨zeroExtend p X W f y j,post p X (f ∘ W) (imageY W f y) j,zeroExtend_nonneg p X W f y j,
    (post p X (f ∘ W) (imageY W f y)).pos j⟩

theorem L_curve (s : ℝ) (hs : 0 ≤ s) :
    L p X W f y s = curve (jobs p X W f y) s := by
  let q := post p X (f ∘ W) (imageY W f y)
  let g := fun j => min (zeroExtend p X W f y j) (s * q j)
  have he : curve (jobs p X W f y) s = ∑ j, g j := by
    rw [curve,jobs,List.map_map]
    exact (List.sum_toFinset g (Finset.nodup_toList (Finset.univ))).symm.trans
      (by rw [Finset.toList_toFinset])
  rw [he,← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (inc X W f y))) ?_]
  · rw [Finset.sum_image (fun _ _ _ _ h => inc_inj X W f y h)]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [zeroExtend_at]
    rfl
  · intro j _ hj
    have e : zeroExtend p X W f y j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact if_neg (fun h => hj (Finset.mem_image.mpr ⟨i,hi,h⟩))
    unfold g
    rw [e,min_eq_left (mul_nonneg hs (q.pos j).le)]

theorem insertion_prices (s : ℝ) (hs : 0 < s) :
    C (jobs p X W f y ++ [unitJob s hs.le]) - C (jobs p X W f y) - s =
      estimate (post p X W y) (truth p X W f y) s := by
  rw [insertion,← L_curve p X W f y s hs.le,L_eq p X W f y hs.le]

end Info.Agg
