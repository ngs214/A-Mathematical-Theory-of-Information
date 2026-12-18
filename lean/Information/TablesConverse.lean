import Information.TablesCounter

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Tables

variable {X Z : Type} [Fintype X] {d : ℕ} [NeZero d] {S : Z → Set X}

theorem some_pos {U : Type} [Fintype U] (q : Law U) : ∃ u, 0 < q.p u := by
  by_contra! h
  have e := sum_le_sum (s := univ) (fun u _ => h u)
  rw [q.total,sum_const_zero] at e
  exact not_le.mpr one_pos e

theorem proportional {U : Type} [Fintype U] (h : Obstruction S d)
    (a : X) {r : ℝ} (hr : 0 < r) (K : Channel X U) (hk : Compatible S (counter h a hr) K)
    (u : U) (i : Z) :
    ∃ t : Tape X d, ∃ b : ℝ, ∀ x ∈ S i, (K x).p u = b * r ^ mark h.word i x t := by
  obtain ⟨D,E,he⟩ := coupling (hk i)
  obtain ⟨t,ht⟩ := some_pos (D u)
  refine ⟨t,(E t).p u / (norm a d r * (D u).p t),fun x hx => ?_⟩
  have e := he x hx u t
  simp only [counter] at e
  rw [← eq_div_iff ht.ne'] at e
  rw [e]
  ring

theorem counter_fails (h : Obstruction S d) (a : X) {r : ℝ} (hr : 1 < r) :
    ¬ Admits S (counter h a (one_pos.trans hr)) := by
  rintro ⟨U,inst,K,hk⟩
  obtain ⟨x₀,h₀⟩ := h.blocked
  obtain ⟨u,hu⟩ := some_pos (K x₀)
  let A := {x | 0 < (K x).p u}
  let g : Digits X d := fun x => (⌊logb r ((K x).p u)⌋ : ℤ)
  have hr' : 0 < r := one_pos.trans hr
  choose t b he using proportional h a hr' K hk u
  have bp : ∀ i, ∀ x ∈ S i, x ∈ A → 0 < b i := by
    intro i x hx hA
    change 0 < (K x).p u at hA
    rw [he i x hx] at hA
    exact pos_of_mul_pos_left hA (pow_nonneg hr'.le _)
  apply h₀ A hu g
  constructor
  · intro i x hx y hy hA
    change 0 < (K y).p u
    rw [he i y hy]
    exact mul_pos (bp i x hx hA) (pow_pos hr' _)
  · intro i
    refine ⟨(t i).1,(⌊logb r (b i)⌋ : ℤ),fun x hx hA => ?_⟩
    dsimp only [g]
    rw [he i x hx,logb_mul (bp i x hx hA).ne' (pow_pos hr' _).ne',logb_pow,
      logb_self_eq_one hr,mul_one,Int.floor_add_natCast,Int.cast_add,
      Int.cast_natCast,mark_mod]

theorem near_uniform (a : X) (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℚ, ∃ hr : 1 < (r:ℝ), ∀ t : Tape X d,
      |(baseLaw a d (one_pos.trans hr)).p t - 1 / (Fintype.card (Tape X d) : ℝ)| < ε := by
  have h : ∀ᶠ r : ℝ in 𝓝 1, ∀ t : Tape X d,
      |r ^ plain a t / norm a d r - 1 / (Fintype.card (Tape X d) : ℝ)| < ε := by
    apply eventually_all.mpr
    intro t
    have hn : Continuous (norm a d) := continuous_finset_sum _ fun i _ => continuous_id.pow _
    have hc : ContinuousAt (fun r : ℝ =>
        |r ^ plain a t / norm a d r - 1 / (Fintype.card (Tape X d) : ℝ)|) 1 :=
      (((continuousAt_id.pow _).div hn.continuousAt (norm_pos a d one_pos).ne').sub
        continuousAt_const).abs
    apply hc.tendsto.eventually_lt_const
    simpa [norm] using he
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (1:ℝ) < 1+δ by linarith)
  exact ⟨r,hr,hδ (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr)]; linarith)⟩

theorem rational_base (a : X) (d : ℕ) [NeZero d] {r : ℚ} (hr : 0 < (r:ℝ)) (t : Tape X d) :
    0 < (baseLaw a d hr).p t ∧ ∃ q : ℚ, (baseLaw a d hr).p t = (q:ℝ) := by
  refine ⟨div_pos (pow_pos hr _) (norm_pos a d hr),
    r ^ plain a t / ∑ s : Tape X d, r ^ plain a s,?_⟩
  simp [baseLaw,norm,Rat.cast_sum]

variable [Fintype Z] [Nonempty Z]

/-- The converse, including one common rational vector, simultaneous permutations,
arbitrarily small entrywise deviations, and distinct rows, even on unused states. -/
theorem no_tree (h : ¬ ∃ E, Join S E Set.univ) :
    ∃ (U : Type) (_ : Fintype U), ∀ ε : ℝ, 0 < ε →
      ∃ (q : Law U) (W : Family X (fun _ : Z => U)),
        (∀ u, 0 < q.p u ∧ (∃ a : ℚ, q.p u = (a:ℝ)) ∧
          |q.p u - 1 / (Fintype.card U : ℝ)| < ε) ∧
        (∀ i x, ∃ e : Equiv.Perm U, ∀ u, (W i x).p u = q.p (e u)) ∧
        (∀ i, Function.Injective (fun x => (W i x).p)) ∧
        (∀ i j, Equivalent (S i ∩ S j) (W i) (W j)) ∧ ¬ Admits S W := by
  obtain ⟨d,hd,⟨o⟩⟩ := obstruction h
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨a,_⟩ := o.blocked
  refine ⟨Tape X d,inferInstance,fun ε he => ?_⟩
  obtain ⟨r,hr,he'⟩ := near_uniform a d he
  have hp := one_pos.trans hr
  exact ⟨baseLaw a d hp,counter o a hp,fun t =>
    ⟨(rational_base a d hp t).1,(rational_base a d hp t).2,he' t⟩,
    counter_perm o a hp,counter_distinct o a hr,counter_overlap o a hp,counter_fails o a hr⟩

/-- T6. Both directions quantify over the original supports; no positivity or
uniformity restriction is imposed on the universal family. -/
theorem local_global :
    (∀ (Y : Z → Type) (_ : ∀ z, Fintype (Y z)) (W : Family X Y),
      (∀ i j, Equivalent (S i ∩ S j) (W i) (W j)) → Admits S W) ↔
    ∃ E, Join S E Set.univ := by
  constructor
  · intro h
    by_contra e
    obtain ⟨U,inst,k⟩ := no_tree e
    obtain ⟨_,W,_,_,_,he,ne⟩ := k 1 one_pos
    exact ne (h _ _ W he)
  · rintro ⟨E,he⟩ Y inst W hw
    exact all_tests he hw

end Info.Tables
