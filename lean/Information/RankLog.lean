import Information.RankAtoms

/-! Logarithmic cost (order zero). The finite defect bound and its application
    to arbitrary tuples using the same independent draw. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {Ω I A B Y Z : Type} [Fintype Ω] [Fintype I] {N d : ℕ}

lemma Law.jensen_exp (p : Law Ω) (f : Ω → ℝ) :
    (2:ℝ)^p.mean f ≤ p.mean fun u => (2:ℝ)^f u := by
  let a := p.mean f
  have hh : p.mean (fun u => log 2 * (f u - a) + 1) = 1 := by
    rw [Law.mean_add, Law.mean_smul, Law.mean_sub, Law.mean_const, Law.mean_const]
    simp [a]
  calc
    _ = p.mean (fun u => (2:ℝ)^a * (log 2 * (f u - a) + 1)) := by
      rw [Law.mean_smul, hh, mul_one]
    _ ≤ _ := by
      apply Law.mean_mono
      intro u
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity : (0:ℝ) ≤ 2^a)).trans_eq ?_
      rw [← rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring

variable {p : Law Ω} {X : Ω → A} {W : Ω → Y}

lemma meanD_bound (hn : 0 < N) (s : Orders p X W N) (hd : SupportLe X W d) :
    0 ≤ (p.pair (aux hn)).mean (D s) ∧
    (p.pair (aux hn)).mean (D s) ≤ logb 2 (h (d*N) / h N) := by
  refine ⟨Law.mean_nonneg _ (D_nonneg s), ?_⟩
  have hm := ((p.pair (aux hn)).jensen_exp (D s)).trans (D_bound hn s hd)
  exact (le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) hm)).mpr hm

lemma schedule_lower (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :
    idx x.2 ≤ s.rank x := by
  rw [s.count, Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ j : Fin N,
    if s.ord (i,j) ≤ s.ord x then (1:ℝ) else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num) (mem_univ x.1))
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have sub : Iic x.2 ⊆ univ.filter (fun j : Fin N => s.ord (x.1,j) ≤ s.ord x) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases (mem_Iic.mp hj).eq_or_lt with e|lt
    · simp [e]
    by_contra! hlt
    have hq := s.sorted hlt.le
    have hjx : idx j < idx x.2 := by unfold idx; exact_mod_cast Nat.add_lt_add_right lt 1
    exact (div_lt_div_of_pos_left (q.pos x.1) (idx_pos j) hjx).not_le hq
  have hc := card_le_card sub
  rw [Fin.card_Iic] at hc
  unfold idx
  exact_mod_cast hc

lemma R_zero {a : A} (s : Orders p (fun _ => a) W N) (u : Ω × Fin N) :
    R s u = idx u.2 := by
  let t := tag (fun _ => a) W u.1
  have hi : R s u ≤ idx u.2 / prob p (fun _ => a) W u.1 :=
    schedule (post p (fun _ => a) W t.1) (s t.1) (t.2, u.2)
  rw [prob_const, div_one] at hi
  exact le_antisymm hi (schedule_lower (post p (fun _ => a) W t.1) (s t.1) (t.2,u.2))

lemma meanD_eq (hn : 0 < N) (s : Orders p X W N) :
    (p.pair (aux hn)).mean (D s) =
      H p X W - (p.pair (aux hn)).mean (fun u => logb 2 (R s u / idx u.2)) := by
  have h : D s = fun u => -logb 2 (prob p X W u.1) - logb 2 (R s u / idx u.2) := by
    funext u
    rw [D_eq, logb_div (R_pos s u).ne' (idx_pos u.2).ne']
    ring
  rw [h, Law.mean_sub, Law.pair_mean]
  simp only [Law.mean_const, H]

/-- L3, order zero, arbitrary finite N and conditional supports. -/
theorem harmonic_zero_order (hn : 0 < N) (s : Orders p X W N) (hd : SupportLe X W d) :
    let increment := (p.pair (aux hn)).mean (fun u => logb 2 (R s u)) -
      (aux hn).mean (fun j => logb 2 (idx j))
    0 ≤ H p X W - increment ∧ H p X W - increment ≤ logb 2 (h (d*N) / h N) := by
  have he := meanD_bound hn s hd
  rw [meanD_eq] at he
  have e : (p.pair (aux hn)).mean (fun u => logb 2 (R s u / idx u.2)) =
      (p.pair (aux hn)).mean (fun u => logb 2 (R s u)) - (aux hn).mean (fun j => logb 2 (idx j)) := by
    simp_rw [fun u => logb_div (b := 2) (R_pos s u).ne' (idx_pos u.2).ne']
    rw [Law.mean_sub]
    congr 1
    rw [Law.pair_mean]
    exact p.mean_const ((aux hn).mean (fun j => logb 2 (idx j)))
  rw [e] at he
  exact he

end Info.Rank
