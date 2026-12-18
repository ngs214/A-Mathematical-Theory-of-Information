import Information.RankSingle

/-! T3 above order -1, comparison with any independent auxiliary and
    the sharp supremum via the power-biased law. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N d : ℕ}

lemma schedule_mean (a q : Law I) (b : Law J) (f : ℝ → ℝ)
    (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    (a.pair b).mean (fun x => f (G (a.pair b) x)) ≤
      (a.pair b).mean (fun x => f (G b x.2 / q x.1)) := by
  let e := Equiv.prodCongr (Equiv.refl I) (sort b.mass).ord
  let s := sort (priority q (Fintype.card J))
  refine (rank_min _ (sort _) (relabel e s.ord) f hf).trans ?_
  exact Law.mean_mono _ (fun x => hf _ _ (s.pos (e x)) (schedule q s (e x)))

lemma schedule_power (a : Law I) (b : Law J) (hr : -1 < r) :
    r * (moment (a.pair b) (G (a.pair b)) r / moment b (G b) r) ≤ r * V a r := by
  have h := schedule_mean a (share a r) b _ (signed_pow_mono r)
  rw [Law.mean_smul, Law.mean_smul] at h
  rw [← mul_div_assoc, div_le_iff₀ (moment_pos b r)]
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

lemma schedule_log (a : Law I) (b : Law J) :
    (a.pair b).mean (fun x => logb 2 (G (a.pair b) x)) -
      b.mean (fun j => logb 2 (G b j)) ≤ a.mean (fun i => - logb 2 (a i)) := by
  have h := schedule_mean a a b _ log_mono
  rw [sub_le_iff_le_add]
  refine h.trans_eq ?_
  rw [Law.pair_mean]
  have hw (u : I) : b.mean (fun j => logb 2 (G b j / a u)) =
      -logb 2 (a u) + b.mean (fun j => logb 2 (G b j)) := by
    simp_rw [fun j => logb_div (b:=2) ((sort b.mass).pos j).ne' (a.pos u).ne']
    rw [Law.mean_sub, Law.mean_const]
    ring
  simp only [hw, Law.mean_add, Law.mean_const]

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem increment_le (b : Law J) (hr : -1 < r) :
    increment P A b r ≤ arimoto P A r := by
  by_cases h : r = 0
  · subst r
    have hm := P.mean_mono (fun y => schedule_log (A y) b)
    rw [Law.mean_sub, Law.mean_const] at hm
    simpa [increment, C, condCost, arimoto] using hm
  rw [increment_nonzero P A b h, arimoto, if_neg h]
  have hm := P.mean_mono (fun y => schedule_power (A y) b hr)
  rw [Law.mean_smul, Law.mean_smul] at hm
  exact signed_log_le h (ratio_pos _ _ _ _) (P.mean_pos (fun y => V_pos (A y) r)) hm

lemma card_bound : ∃ d : ℕ, 0 < d ∧ ∀ y, Fintype.card (F y) ≤ d :=
  ⟨1 + ∑ y, Fintype.card (F y), by omega, fun y =>
    (single_le_sum (f:=fun y => Fintype.card (F y)) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (by omega)⟩

lemma log_ratio_lim (hd : 0 < d) :
    Tendsto (fun n => logb 2 (h (d*(n+1)) / h (n+1))) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => log d / h (n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (h_lim.comp (tendsto_add_atTop_nat 1))
  have hq : Tendsto (fun n => h (d*(n+1)) / h (n+1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => log d / h (n+1) + 1) atTop (𝓝 1) from by
        simpa using hl.add_const (1:ℝ)) (fun n => ?_) (fun n => ?_)
    · exact (one_le_div (h_pos (Nat.succ_pos n))).mpr (h_mono (Nat.le_mul_of_pos_left _ hd))
    · rw [← sub_le_iff_le_add, div_sub_one (h_pos (Nat.succ_pos n)).ne']
      exact div_le_div_of_nonneg_right (h_diff (Nat.succ_pos n) hd) (h_pos (Nat.succ_pos n)).le
  simpa using (continuousAt_logb (b:=2) one_ne_zero).tendsto.comp hq

theorem increment_lim (hr : -1 < r) :
    Tendsto (fun n => increment P A (z (Nat.succ_pos n) r) r) atTop (𝓝 (arimoto P A r)) := by
  obtain ⟨d,hd,hs⟩ := card_bound (F:=F)
  have h := squeeze_zero (fun n => (harmonic_aux P A (Nat.succ_pos n) hr hs).1)
    (fun n => (harmonic_aux P A (Nat.succ_pos n) hr hs).2) (log_ratio_lim hd)
  simpa using h.const_sub (arimoto P A r)

theorem sup_increment (hr : -1 < r) : U P A r = arimoto P A r := by
  have hu : ∀ v ∈ increments P A r, v ≤ arimoto P A r := by
    rintro _ ⟨J,fJ,b,rfl⟩
    exact increment_le P A b hr
  have hm (n : ℕ) : increment P A (z (Nat.succ_pos n) r) r ∈ increments P A r :=
    ⟨Fin (n+1), inferInstance, z _ _, rfl⟩
  exact le_antisymm (csSup_le ⟨_,hm 0⟩ hu)
    (le_of_tendsto (increment_lim P A hr) (Eventually.of_forall fun n =>
      le_csSup ⟨_,hu⟩ (hm n)))

end Info.Rank
