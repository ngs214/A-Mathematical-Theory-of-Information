import Information.RankState

/-! Original-prior ranks, conditioned only after the saving has been computed. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {N : ℕ}
variable (p : Info.Law X) (K : Channel X Y) (J : Channel X Z) (f : Z → Y)

def atState (hn : 0 < N) (i : X) (g : Path p J × Fin N → ℝ) :=
  ((jointLaw p J).pair (aux hn)).mean (fun a => if state p J a.1 = i then g a else 0) / p.p i

lemma atState_density (hf : projects K J f) (hn : 0 < N) {i : X} (hi : 0 < p.p i) :
    atState p J hn i (fun a => density (jointLaw p J) (state p J) (f ∘ lastObs p J)
      (state p J) (lastObs p J) a.1) = derivWithin (L p K J i) (Set.Ici 0) 0 := by
  rw [atState,Law.pair_mean,(state_slope p K J f hf hi).derivWithin
    (uniqueDiffOn_Ici _ _ Set.left_mem_Ici)]
  simp only [path_density p K J f hf,Law.mean_const]
  have h := path_expect p J (fun j z => if j = i then logb 2 (condRatio p K J f j z) else 0)
  rw [h]
  simp only [mul_ite,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,if_true,
    mul_div_cancel_left₀ _ hi.ne',stateInfo]

lemma atState_error (hn : 0 < N) {i : X} (hi : 0 < p.p i)
    (g : Path p J × Fin N → ℝ) :
    |atState p J hn i g| ≤ atState p J hn i (fun a => |g a|) ∧
    atState p J hn i (fun a => |g a|) ≤
      ((jointLaw p J).pair (aux hn)).mean (fun a => |g a|) / p.p i := by
  let P := (jointLaw p J).pair (aux hn)
  simp only [atState,abs_div,abs_of_pos hi]
  constructor
  · apply div_le_div_of_nonneg_right _ hi.le
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul,abs_of_pos (P.pos a)]
    by_cases h : state p J a.1 = i <;> simp [h,P]
  · apply div_le_div_of_nonneg_right _ hi.le
    exact Law.mean_mono _ fun a => by split; exact le_rfl; exact abs_nonneg _

abbrev stateOrders (N : ℕ) := Orders (jointLaw p J) (state p J) (lastObs p J) N
abbrev coarseOrders (N : ℕ) := Orders (jointLaw p J) (state p J) (f ∘ lastObs p J) N

theorem state_bound (hf : projects K J f) (hn : 0 < N) {i : X} (hi : 0 < p.p i)
    (s : coarseOrders p J f N) (t : stateOrders p J N) :
    |atState p J hn i (saving s t) - derivWithin (L p K J i) (Set.Ici 0) 0| ≤
      atState p J hn i (fun a => |err s t a|) ∧
    atState p J hn i (fun a => |err s t a|) ≤
      ((jointLaw p J).pair (aux hn)).mean (fun a => |err s t a|) / p.p i := by
  have he := atState_error p J hn hi (err s t)
  have hd := atState_density p K J f hf hn hi
  rw [← hd]
  have hh (u v : Path p J × Fin N → ℝ) : atState p J hn i u - atState p J hn i v =
      atState p J hn i (fun a => u a - v a) := by
    rw [atState,atState,atState,← sub_div,← Law.mean_sub]
    congr 2
    funext a
    split <;> simp
  rw [hh]
  exact he

theorem state_limit (hf : projects K J f) {i : X} (hi : 0 < p.p i)
    (s : ∀ n, coarseOrders p J f (n+1)) (t : ∀ n, stateOrders p J (n+1)) :
    Tendsto (fun n => atState p J (Nat.succ_pos n) i (saving (s n) (t n))) atTop
      (𝓝 (derivWithin (L p K J i) (Set.Ici 0) 0)) := by
  have h := (paired_Lr s t (r:=1) le_rfl).div_const (p.p i)
  simp only [rpow_one,zero_div] at h
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq]
    have hh := state_bound p K J f hf (Nat.succ_pos n) hi (s n) (t n)
    exact hh.1.trans hh.2) h)

end Info.Rank
