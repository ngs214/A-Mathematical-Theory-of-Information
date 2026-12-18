import Information.RankMinimum

/-! The only candidate in rank one witnesses a strict schedule gap
    for every nontrivial posterior. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ}

lemma Law.lt_one (a : Law I) (hi : 1 < Fintype.card I) (i : I) : a i < 1 := by
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hi
  obtain ⟨j,hj⟩ := exists_ne i
  exact (single_lt_sum (f:=a.mass) hj (mem_univ _) (mem_univ _) (a.pos _)
    (fun k _ _ => (a.pos k).le)).trans_eq a.total

lemma Law.mean_strict (a : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) (i : I)
    (hi : f i < g i) : a.mean f < a.mean g :=
  sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (a.pos j).le)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left hi (a.pos i)⟩

lemma signed_strict (hne : r ≠ 0) (u v : ℝ) (hu : 0 < u) (h : u < v) :
    r * u^r < r * v^r := by
  rcases lt_or_gt_of_ne hne with e|e
  · exact mul_lt_mul_of_neg_left (rpow_lt_rpow_of_neg hu h e) e
  · exact mul_lt_mul_of_pos_left (rpow_lt_rpow hu.le h e) e

lemma strict_schedule (a q : Law I) (b : Law J) (f : ℝ → ℝ)
    (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v)
    (hft : ∀ u v, 0 < u → u < v → f u < f v) (hi : 1 < Fintype.card I) :
    (a.pair b).mean (fun x => f (G (a.pair b) x)) <
      (a.pair b).mean (fun x => f (G b x.2 / q x.1)) := by
  let e := Equiv.prodCongr (Equiv.refl I) (sort b.mass).ord
  let s := sort (priority q (Fintype.card J))
  let u := relabel e s.ord
  let x := u.symm ⟨0,Fintype.card_pos_iff.mpr (a.pair b).nonempty⟩
  refine lt_of_le_of_lt (rank_min _ (sort _) u f hf) ?_
  refine Law.mean_strict _ (fun x => hf _ _ (s.pos (e x)) (schedule q s (e x))) x ?_
  apply hft _ _ (idx_pos _)
  have h1 : idx (u x) = 1 := by simp [x,idx]
  rw [h1, one_lt_div (q.pos _)]
  exact (q.lt_one hi _).trans_le (by unfold G Sorted.rank idx; simp)

lemma strict_power (a : Law I) (b : Law J) (hr : -1 < r) (hne : r ≠ 0) (hi : 1 < Fintype.card I) :
    r * (moment (a.pair b) (G (a.pair b)) r / moment b (G b) r) < r * V a r := by
  have h := strict_schedule a (share a r) b _ (signed_pow_mono r) (signed_strict hne) hi
  rw [Law.mean_smul, Law.mean_smul] at h
  rw [← mul_div_assoc, div_lt_iff₀ (moment_pos b r)]
  refine h.trans_eq ?_
  rw [mul_assoc]
  congr 1
  rw [Law.pair_mean, Law.mean]
  calc
    _ = ∑ i, share a r i * (V a r * moment b (G b) r) := by
      refine sum_congr rfl fun i _ => ?_
      rw [share_scale a hr, moment, Law.mean, Law.mean, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hq := (share a r).pos i
      rw [rpow_add hq, rpow_one, div_rpow (Sorted.pos _ _).le hq.le]
      field_simp
      unfold G
      ring
    _ = _ := by rw [← sum_mul, (share a r).total, one_mul]

lemma strict_log (a : Law I) (b : Law J) (hi : 1 < Fintype.card I) :
    (a.pair b).mean (fun x => logb 2 (G (a.pair b) x)) -
      b.mean (fun j => logb 2 (G b j)) < a.mean (fun i => - logb 2 (a i)) := by
  have h := strict_schedule a a b _ log_mono (fun _ _ h1 h2 =>
    logb_lt_logb (by norm_num) h1 h2) hi
  rw [sub_lt_iff_lt_add]
  refine h.trans_eq ?_
  rw [Law.pair_mean]
  have hw (u : I) : b.mean (fun j => logb 2 (G b j / a u)) =
      -logb 2 (a u) + b.mean (fun j => logb 2 (G b j)) := by
    simp_rw [fun j => logb_div (b:=2) ((sort b.mass).pos j).ne' (a.pos u).ne']
    rw [Law.mean_sub, Law.mean_const]
    ring
  simp only [hw, Law.mean_add, Law.mean_const]


lemma low_strict (a : Law I) (b : Law J) (hr : r < 0) (hd : 1 < Fintype.card I) :
    best a < moment (a.pair b) (G (a.pair b)) r / moment b (G b) r := by
  rw [lt_div_iff₀ (moment_pos _ _)]
  have hi := moment_min (a.pair b) (rowOrder a b) r
  have h : moment (a.pair b) (fun x => idx (rowOrder a b x)) r ≤
      moment (a.pair b) (G (a.pair b)) r := by nlinarith
  refine lt_of_lt_of_le ?_ h
  rw [moment, moment, Law.pair_mean]
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hd
  obtain ⟨j,hj⟩ := exists_ne (winner a)
  have h1 := single_lt_sum (s:=univ) (f:=fun i => a i * b.mean
    (fun k => (idx (rowOrder a b (i,k)))^r)) hj (mem_univ _) (mem_univ _)
    (mul_pos (a.pos _) (b.mean_pos (fun k => rpow_pos_of_pos (idx_pos _) _)))
    (fun i _ _ => (mul_pos (a.pos i) (b.mean_pos (fun k => rpow_pos_of_pos (idx_pos _) _))).le)
  simp only [rowOrder_winner] at h1
  exact h1

lemma signed_log_lt {x y : ℝ} (hne : r ≠ 0) (hx : 0 < x) (hy : 0 < y) (h : r*x < r*y) :
    logb 2 x / r < logb 2 y / r := by
  refine lt_of_le_of_ne (signed_log_le hne hx hy h.le) ?_
  intro e
  have el := (div_left_inj' hne).mp e
  have ex : x = y := by
    rw [← rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hx, el,
      rpow_logb (by norm_num) (by norm_num) hy]
  exact h.ne (congrArg (fun z => r*z) ex)

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem strict_increment (b : Law J) (r : ℝ) (y : Y) (hd : 1 < Fintype.card (F y)) :
    increment P A b r < U P A r := by
  rw [all_order_sup]
  by_cases h : r = 0
  · subst r
    have hm := P.mean_strict (fun y => schedule_log (A y) b) y (strict_log (A y) b hd)
    rw [Law.mean_sub, Law.mean_const] at hm
    simpa [increment, C, condCost, arimoto] using hm
  rcases lt_or_ge (-1) r with e|e
  · rw [if_pos e, increment_nonzero P A b h, arimoto, if_neg h]
    have hm := P.mean_strict (fun y => schedule_power (A y) b e) y
      (strict_power (A y) b e h hd)
    rw [Law.mean_smul, Law.mean_smul] at hm
    exact signed_log_lt h (ratio_pos _ _ _ _) (P.mean_pos (fun y => V_pos (A y) r)) hm
  change increment P A b r < target P A r
  have hr : r < 0 := by linarith
  rw [target_low P A e, increment_nonzero _ _ _ hr.ne]
  have hlo := P.mean_strict (fun y => low_order_compare (A y) b hr) y (low_strict (A y) b hr hd)
  exact signed_log_lt hr.ne (ratio_pos _ _ _ _)
    (P.mean_pos (fun y => (A y).pos _)) (mul_lt_mul_of_neg_left hlo hr)

end Info.Rank
