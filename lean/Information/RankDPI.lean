import Information.RankSelection

/-! Blackwell processing for every list budget and data processing by
    the limit of the paired rank savings, on the actual common space. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {Ω X Y Z : Type} [Fintype Ω] {N : ℕ}

/-- The finite kernel for the second observation depends only on the
    first, conditional on any realized state and first observation. -/
def processed (p : Law Ω) (x : Ω → X) (w : Ω → Y) (v : Ω → Z) :=
  ∃ D : Channel (Values w) (Values v), ∀ a : Σ y, Row x w y, ∀ z,
    (∑ u, if tag x w u = a ∧ (tag x v u).1 = z then p u else 0) =
      joint p x w a * (D a.1).p z

variable {p : Law Ω} {x : Ω → X} {w : Ω → Y} {v : Ω → Z}

lemma sample_expectation (h : processed p x w v) (f : Values v → X → ℝ) :
    ∃ D : Channel (Values w) (Values v),
      p.mean (fun u => f (tag x v u).1 (x u)) =
        (obs p x w).mean (fun y => ∑ z, (D y).p z *
          (post p x w y).mean (fun i => f z i.val)) := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D,?_⟩
  calc
    _ = ∑ a : Σ y, Row x w y, ∑ z : Values v,
        (∑ u, if tag x w u = a ∧ (tag x v u).1 = z then p u else 0) * f z a.2.val := by
      simp only [sum_mul,ite_mul,zero_mul,← ite_and]
      simp_rw [sum_comm (s:=@univ (Values v) _) (t:=@univ Ω _)]
      rw [sum_comm]
      simp [Law.mean,ite_and,tag]
    _ = _ := by
      simp_rw [hD]
      rw [Fintype.sum_sigma,Law.mean]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [Law.mean,mul_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have ho := (obs p x w).pos y
      unfold post
      dsimp only
      field_simp
      ring

theorem list_DPI (h : processed p x w v) (hn : 0 < N)
    (s : Orders p x w N) (t : Orders p x v N) (k : ℕ) :
    (p.pair (aux hn)).mean (test t k) ≤ (p.pair (aux hn)).mean (test s k) := by
  let f := fun z i => (aux hn).mean (fun j => if simulated t z k i j then 1 else 0)
  obtain ⟨D,hd⟩ := sample_expectation h f
  rw [Law.pair_mean,Law.pair_mean]
  simp only [f,simulated_actual] at hd
  rw [hd]
  let g := fun (y : Values w) (i : Row x w y) =>
    (aux hn).mean (fun j => hit ((s y).ord (i,j)).val k)
  rw [show p.mean (fun a => (aux hn).mean (fun j => test s k (a,j))) =
      (obs p x w).mean (fun y => (post p x w y).mean (g y)) from disintegrate p x w g]
  apply Law.mean_mono
  intro y
  refine (sum_le_sum (g:=fun z => (D y).p z * (post p x w y).mean (g y)) (fun z _ => mul_le_mul_of_nonneg_left ?_ ((D y).nonneg z))).trans_eq ?_
  · have hs := simulation_bound hn s t y z k
    rw [Law.pair_mean,Law.pair_mean] at hs
    exact hs
  · rw [← sum_mul,(D y).total,one_mul]

theorem weighted_DPI (h : processed p x w v) (hn : 0 < N)
    (s : Orders p x w N) (t : Orders p x v N) (n : ℕ) :
    (p.pair (aux hn)).mean (fun a =>
      tick n * (test t (n+1) a - test s (n+1) a)) ≤ 0 := by
  rw [Law.mean_smul,Law.mean_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (tick_nonneg n) (sub_nonpos.mpr (list_DPI h hn s t _))

theorem saving_DPI (h : processed p x w v) (hn : 0 < N)
    (s : Orders p x w N) (t : Orders p x v N) :
    (p.pair (aux hn)).mean (saving s t) ≤ 0 := by
  simp only [Law.mean,decompose s t,mul_sum]
  rw [sum_comm]
  exact sum_nonpos fun n _ => weighted_DPI h hn s t n

theorem information_DPI (h : processed p x w v) :
    H p x (fun _ => ()) - H p x v ≤ H p x (fun _ => ()) - H p x w := by
  rw [sub_le_sub_iff_left]
  apply sub_nonpos.mp
  refine le_of_tendsto (mean_saving_limit (fun n => orders p x w (n+1))
    (fun n => orders p x v (n+1))) (Eventually.of_forall fun n => ?_)
  exact saving_DPI h _ _ _

end Info.Rank
