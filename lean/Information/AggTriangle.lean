import Information.AggSymmetry
import Information.TablesTriangle
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Triangle
open Obs

theorem zeros (t : X → ℝ) (ht : ∑ i, t i = 1) :
    Rank.hell A.W t = ∑ z, if t z = 0 then (1:ℝ)/2 else 0 := by
  refine sum_congr rfl fun z _ => ?_
  by_cases h : t z = 0
  · rw [if_pos h]
    have he : ∀ i, ((A.W i).p z) ^ t i = ((1:ℝ)/2) ^ t i := by
      intro i
      by_cases hi : z = i
      · subst i; simp [h]
      · simp [A,hi]
    simp_rw [he]
    rw [← rpow_sum_of_pos (by norm_num),ht,rpow_one]
  rw [if_neg h]
  apply prod_eq_zero (mem_univ z)
  simp [A,zero_rpow h]

def triple (a b c : ℝ) (i : X) := if i = 0 then a else if i = 1 then b else c

theorem triangle_limits :
    Rank.hell A.W (triple 0 1 0) = 1 ∧
    Tendsto (fun p : ℝ => Rank.hell A.W (triple p (1-p) 0)) (𝓝[>] 0) (𝓝 (1/2)) ∧
    Tendsto (fun p : ℝ => Rank.hell A.W (triple p (1-2*p) p)) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ a b c : ℝ, a+b+c=1 → Rank.hell A.W (triple a b c) =
      (if a = 0 then (1:ℝ)/2 else 0) + (if b = 0 then (1:ℝ)/2 else 0) +
        (if c = 0 then (1:ℝ)/2 else 0) := by
    intro a b c h
    have k : ∑ i, triple a b c i = 1 := by
      simpa [Fin.sum_univ_three,triple,show (2:X) ≠ 0 by decide,show (2:X) ≠ 1 by decide] using h
    rw [zeros _ k,Fin.sum_univ_three]
    simp [triple,show (2:X) ≠ 0 by decide,show (2:X) ≠ 1 by decide]
  refine ⟨by norm_num [he],?_,?_⟩
  · apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
      with p hp hp'
    rw [he _ _ _ (by ring),if_neg (show 0 < p from hp).ne',
      if_neg (sub_pos.mpr (show p < 1 from hp')).ne']
    norm_num
  · apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with p hp hp'
    rw [he _ _ _ (by ring),if_neg (show 0 < p from hp).ne',
      if_neg (show 0 < 1-2*p by linarith [show p < 1/2 from hp']).ne']
    norm_num

theorem triangle_gates (t : Law X) :
    transform t Set.univ A.W = 0 ∧ transform t Set.univ (idChan X) = 0 := by
  constructor
  · refine sum_eq_zero fun z _ => ?_
    rw [gated,if_neg]
    intro h
    simpa [A] using h z (Set.mem_univ z)
  · refine sum_eq_zero fun z _ => ?_
    rw [gated,if_neg]
    intro h
    obtain ⟨i,hi⟩ := exists_ne z
    simpa [idChan,Law.pure,hi] using h i (Set.mem_univ i)

end Info.Triangle
