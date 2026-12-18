import Information.RankMinimum
import Information.RankPosition

/-! Schedule rounding and the example of an unchanged second guess. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I : Type} [Fintype I] {N : ℕ}

lemma schedule_floor (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :
    idx x.2 ≤ s.rank x ∧
    s.rank x ≤ ∑ i, (⌊idx x.2 * q i / q x.1⌋₊ : ℝ) ∧
    (∑ i, (⌊idx x.2 * q i / q x.1⌋₊ : ℝ)) ≤ idx x.2 / q x.1 := by
  have hp := q.pos x.1
  have hj := idx_pos x.2
  refine ⟨schedule_lower q s x,?_,?_⟩
  · rw [s.count,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    have h := row_count (fun j => s.ord (i,j) ≤ s.ord x) (div_pos hp hj).le (q.pos i).le
      (fun j h => by rw [mul_comm]; exact (le_div_iff₀ (idx_pos j)).mp (s.sorted h))
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_div_assoc,div_le_iff₀ hj,mul_comm (q i)] at h
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.le_floor ((le_div_iff₀ hp).mpr h)
  · apply le_trans (sum_le_sum (fun i _ => Nat.floor_le
      (div_nonneg (mul_pos hj (q.pos i)).le hp.le)))
    rw [← sum_div,← mul_sum,q.total,mul_one]

def trialKey (q : Law Bool) (x : Bool × Fin 100) := toLex (-priority q 100 x, x.1)

lemma trial_order (q : Law Bool) :
    ∃ s : Sorted (priority q 100), ∀ x y, s.ord x ≤ s.ord y →
      trialKey q x ≤ trialKey q y := by
  let e := Fintype.equivFin (Bool × Fin 100)
  let f := fun k => trialKey q (e.symm k)
  let σ := Tuple.sort f
  let o := e.trans σ.symm
  have h (x y) (hxy : o x ≤ o y) : trialKey q x ≤ trialKey q y := by
    have g : σ.symm (e x) ≤ σ.symm (e y) := hxy
    have hh : f (σ (σ.symm (e x))) ≤ f (σ (σ.symm (e y))) := Tuple.monotone_sort f g
    simpa [f] using hh
  exact ⟨⟨o,fun {x y} hxy => neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ (h x y hxy))⟩,h⟩

lemma trial_count (q : Law Bool) (s : Sorted (priority q 100))
    (hs : ∀ x y, s.ord x ≤ s.ord y → trialKey q x ≤ trialKey q y)
    (k : Fin 100) (hk : (idx k) * q true = 10 * q false) :
    s.rank (true,9) = 10 + idx k := by
  have h : ∀ b j, s.ord (b,j) ≤ s.ord (true,9) ↔ j ≤ (if b then (9 : Fin 100) else k) := by
    intro b j
    have hj := idx_pos j
    have hv : idx (9 : Fin 100) = 10 := by norm_num [idx,show (9:Fin 100).val = 9 by decide,show (39:Fin 100).val = 39 by decide,show (89:Fin 100).val = 89 by decide]
    have hj' := q.pos true
    constructor
    · intro he
      have ht := (div_le_div_iff₀ (idx_pos _) hj).mp (s.sorted he)
      simp only [hv] at ht
      apply idx_strict.le_iff_le.mp
      cases b <;> simp only [if_true,Bool.false_eq_true,if_false,hv] <;> nlinarith
    · intro he
      by_contra hn'
      have hn := lt_of_not_ge hn'
      have hh := Prod.Lex.le_iff.mp (hs _ _ hn.le)
      change -(priority q 100 (true,9)) < -(priority q 100 (b,j)) ∨
        -(priority q 100 (true,9)) = -(priority q 100 (b,j)) ∧ true ≤ b at hh
      have hjj := idx_mono he
      rcases hh with h|h
      · have ht := (div_lt_div_iff₀ hj (idx_pos _)).mp (neg_lt_neg_iff.mp h)
        cases b <;> simp only [if_true,Bool.false_eq_true,if_false,hv] at hjj ht <;> nlinarith
      · have hb : b = true := by cases b; exact (show ¬true ≤ false by decide).elim h.2; rfl
        subst b
        have hne : j ≠ 9 := fun e => hn.ne (by rw [e])
        have hlt := idx_strict (lt_of_le_of_ne (show j ≤ 9 from he) hne)
        exact (div_lt_div_of_pos_left hj' hj hlt).ne (neg_inj.mp h.1)
  rw [s.count,Fintype.sum_prod_type]
  simp only [h,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  have e (t : Fin 100) : (∑ j : Fin 100, if j ≤ t then (1:ℝ) else 0) = idx t := by
    rw [← sum_filter,show univ.filter (fun j => j ≤ t) = Iic t by ext; simp]
    simp [Fin.card_Iic,idx]
  rw [e,e]
  norm_num [idx,show (9:Fin 100).val = 9 by decide,show (39:Fin 100).val = 39 by decide,show (89:Fin 100).val = 89 by decide]

def trialPrior (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Law Bool :=
  ⟨fun b => if b then p else 1-p,fun b => by dsimp;split; exact hp; exact sub_pos.mpr hp',
    by simp [Fintype.sum_bool]⟩

theorem rank_example :
    let a := trialPrior (1/10) (by norm_num) (by norm_num)
    let b := trialPrior (1/5) (by norm_num) (by norm_num)
    ∃ s : Sorted (priority a 100), ∃ t : Sorted (priority b 100),
      s.rank (true,9) = 100 ∧ t.rank (true,9) = 50 ∧
      logb 2 (s.rank (true,9) / t.rank (true,9)) = 1 := by
  intro a b
  obtain ⟨s,hs⟩ := trial_order a
  obtain ⟨t,ht⟩ := trial_order b
  refine ⟨s,t,?_⟩
  rw [trial_count a s hs 89 (by norm_num [idx,show (9:Fin 100).val = 9 by decide,show (39:Fin 100).val = 39 by decide,show (89:Fin 100).val = 89 by decide,a,trialPrior]),
    trial_count b t ht 39 (by norm_num [idx,show (9:Fin 100).val = 9 by decide,show (39:Fin 100).val = 39 by decide,show (89:Fin 100).val = 89 by decide,b,trialPrior])]
  norm_num [idx,show (9:Fin 100).val = 9 by decide,show (39:Fin 100).val = 39 by decide,show (89:Fin 100).val = 89 by decide]

end Info.Rank
