import Information.RankCoin

/-! The position within an erased pair remains uniform. All the displayed
    ranks are genuine decreasing-probability positions. -/
noncomputable section
namespace Info.Rank.Four
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {I : Type} [Fintype I]

def label (b : Bool) : Fin 2 := if b then 1 else 0

def pairedTest (a : Law I) (s : Sorted a.mass) (f : ℝ → ℝ → ℝ) (b disclosed : Bool) :=
  a.mean (fun j => let r := (coinOrdering a s).rank (j,label b)
                   f r (if disclosed then s.rank j else r))

theorem paired_distribution (a : Law I) (s : Sorted a.mass) (f : ℝ → ℝ → ℝ) :
    expected true (fun x y o => pairedTest a s f (inside x y.1) o.isSome) =
    expected false (fun x y o => pairedTest a s f (inside x y.1) o.isSome) := by
  rw [position_law,position_law]

lemma harmonic_positions {N : ℕ} (hn : 0 < N) :
    ∃ s : Sorted (aux hn).mass, ∀ j b, s.rank j = idx j ∧
      (coinOrdering (aux hn) s).rank (j,label b) =
        2 * (idx j - 1) + (if b then 2 else 1) := by
  have ha : Antitone (aux hn).mass :=
    fun i j h => div_le_div_of_nonneg_right
      (one_div_le_one_div_of_le (idx_pos i) (idx_mono h)) (h_pos hn).le
  refine ⟨asIndex ha,fun j b => ⟨rfl,?_⟩⟩
  rw [coin_rank,asIndex_rank]
  cases b <;> norm_num [label,idx]

def markGiven (x : Pt) : Law Pt :=
  ⟨fun z => 1/6 + if x = z then 1/3 else 0,
   fun z => by dsimp;split <;> norm_num,
   by rw [sum_add_distrib];norm_num⟩

lemma mark_posterior (x z : Pt) :
    ∑ y, (initial x).p y * (drawn y).p z = markGiven x z := by
  rw [average (fun y => (drawn y).p z),Fin.sum_univ_three]
  rcases x with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [drawn,pairAt,fixed,endpoint,markGiven,show (2:Dir) ≠ 0 by decide,show (2:Dir) ≠ 1 by decide]

lemma mark_winner (x : Pt) : winner (markGiven x) = x := by
  have he := le_best (markGiven x) x
  unfold best at he
  by_contra hn
  generalize winner (markGiven x) = z at hn he
  norm_num [markGiven,Ne.symm hn] at he

lemma mark_mean (x : Pt) : avgRank (markGiven x) = 2 := by
  let a := markGiven x
  have ht : ∑ z, G a z = 10 := by
    rw [show (∑ z, G a z) = ∑ j : Fin (Fintype.card Pt), idx j from (sort a.mass).ord.sum_comp idx]
    rw [show Fintype.card Pt = 4 by decide]
    norm_num [Fin.sum_univ_succ,idx]
  have hw : G a x = 1 := by
    have h : winner a = x := mark_winner x
    rw [← h]
    simp [G,Sorted.rank,winner,idx]
  have hp (z : Pt) : a z = 1/6 + if x = z then 1/3 else 0 := rfl
  change a.mean (G a) = _
  rw [Law.mean]
  simp only [hp,add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,
    if_true,hw,ht]
  norm_num

theorem mark_values (x : Pt) :
    best (markGiven x) = 1/2 ∧ best fair = 1/2 ∧ avgRank (markGiven x) = 2 ∧
    avgRank fair = 3/2 ∧ avgRank ((markGiven x).pair fair) = 7/2 ∧
      avgRank (fair.pair fair) = 5/2 := by
  have hf : avgRank fair = 3/2 := by
    have ha : Antitone fair.mass := fun _ _ _ => le_rfl
    have he := rank_eq fair (asIndex ha) id (fun _ _ _ h => h)
    simp only [id_eq,asIndex_rank] at he
    rw [avgRank,← he]
    norm_num [Law.mean,fair,Fin.sum_univ_two,idx]
  refine ⟨?_,rfl,mark_mean x,hf,?_,?_⟩
  · rw [best,mark_winner]
    norm_num [markGiven]
  · rw [fair_doubling,mark_mean]
    norm_num
  · rw [fair_doubling,hf]
    norm_num

end Info.Rank.Four
