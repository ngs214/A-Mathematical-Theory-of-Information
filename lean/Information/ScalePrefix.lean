import Information.ScaleTest

/-! Lower test bound for ratios of ranks. Peeling off the smallest
positive mass gives the uniform-prefix representation without division
by a zero prior. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {X : Type} [Fintype X]

theorem prefix_linear (w g : X → ℝ) (s : Rank.Sorted w) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ S : Finset X, S.Nonempty →
      (∀ x ∈ S, ∀ y, s.ord y ≤ s.ord x → y ∈ S) → ∑ x ∈ S, g x ≤ 0) :
    (∑ x, w x * g x) ≤ 0 := by
  let supp (v : X → ℝ) := univ.filter fun i => 0 < v i
  suffices ∀ n (v : X → ℝ), (supp v).card ≤ n → (∀ x, 0 ≤ v x) →
      (∀ x y, s.ord y ≤ s.ord x → v x ≤ v y) → ∑ x, v x * g x ≤ 0 from
    this _ w le_rfl hw (fun _ _ h => s.sorted h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hn hv hm
    by_cases hs : (supp v).Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image _ v hs
      have hp := (mem_filter.mp hi).2
      have hu := h (supp v) hs (by
        intro x hx y hxy
        exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2.trans_le (hm _ _ hxy))⟩)
      let u := fun x => max 0 (v x - v i)
      have hss : supp u ⊂ supp v := by
        constructor
        · intro x hx
          have hh := (mem_filter.mp hx).2
          simp [u] at hh
          exact mem_filter.mpr ⟨mem_univ _,hp.trans hh⟩
        · intro hh
          have hh' := (mem_filter.mp (hh hi)).2
          simp [u] at hh'
      have he := ih _ ((card_lt_card hss).trans_le hn) u le_rfl (fun _ => le_max_left _ _)
        (fun x y hxy => max_le_max le_rfl (sub_le_sub_right (hm x y hxy) _))
      have hid (x : X) : v x * g x =
          u x * g x + v i * (if x ∈ supp v then g x else 0) := by
        by_cases hx : x ∈ supp v
        · rw [if_pos hx]
          unfold u
          rw [max_eq_right (sub_nonneg.mpr (hmin x hx))]
          ring
        · have hz := (hv x).antisymm (le_of_not_gt (fun hh =>
            hx (mem_filter.mpr ⟨mem_univ _,hh⟩)))
          simp [u,← hz,hx,le_of_lt hp]
      simp_rw [hid]
      rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
      exact add_nonpos he (mul_nonpos_of_nonneg_of_nonpos hp.le hu)
    · have hz (x : X) : v x = 0 :=
        le_antisymm (le_of_not_gt (fun hh => hs ⟨x,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)) (hv _)
      simp [hz]

theorem rank_count {w : X → ℝ} (s : Rank.Sorted w) {S : Finset X} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ S, s.rank x ≤ c) : (S.card:ℝ) ≤ c := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image _ s.ord hs
    apply le_trans _ (h _ hx)
    rw [s.count,sum_boole]
    exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hm i hi⟩)
  · simpa [not_nonempty_iff_eq_empty.mp hs] using hc

theorem rank_on_prefix {w : X → ℝ} (s : Rank.Sorted w) {S : Finset X}
    (hs : ∀ x ∈ S, ∀ y, s.ord y ≤ s.ord x → y ∈ S) {x : X} (hx : x ∈ S) :
    s.rank x ≤ (S.card:ℝ) := by
  rw [s.count,sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun y hy => hs x hx y (mem_filter.mp hy).2)

variable {A : Chan} {t : ℝ}

theorem rank_column (τ : Tie) (P : Law A.X) (ht : 1 < t) {S : Finset A.X} (hS : S.Nonempty)
    (hs : ∀ x ∈ S, ∀ y, (τ.prior A P).ord y ≤ (τ.prior A P).ord x → y ∈ S) (y : A.Y) :
    (∑ x, if t ≤ rankRatio τ A P x y then (flat S hS).p x else 0) ≤ 1/t := by
  let b := τ.posterior A P y
  let T := S.filter fun x => t ≤ rankRatio τ A P x y
  have ht' := zero_lt_one.trans ht
  have hb : (T.card:ℝ) ≤ (S.card:ℝ)/t := by
    apply rank_count b (by positivity)
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    apply (le_div_iff₀ ht').mpr
    rw [mul_comm]
    exact ((le_div_iff₀ (b.pos x)).mp hh).trans (rank_on_prefix (τ.prior A P) hs hx)
  have hu : (∑ x, if t ≤ rankRatio τ A P x y then (flat S hS).p x else 0) =
      ∑ _x ∈ T, (S.card:ℝ)⁻¹ := by
    unfold T
    rw [sum_filter]
    conv_rhs => rw [← univ_inter S,← filter_mem_eq_inter]
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S <;> simp [flat,hx]
  rw [hu,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  rw [div_le_div_iff₀ hp ht',one_mul]
  exact (le_div_iff₀ ht').mp hb

theorem rank_lower_test (τ : Tie) (A : Chan) (ht : 1 < t) (m : ℕ+) :
    bestTest (rankRatio τ) A t * (1 - 1/t)^(m.val-1) ≤ pm A m := by
  apply sup_lower
  · exact pow_nonneg (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans ht)).mpr ht.le)) _
  intro P
  let E (x : A.X) (y : A.Y) := t ≤ rankRatio τ A P x y
  let f (x : A.X) := ∑ y, if E x y then (A.W x).p y else 0
  let w := (1 - 1/t)^(m.val-1)
  let g (x : A.X) := f x * w - pm A m
  have hprob (Q : Law A.X) : chance A Q E * w - pm A m = ∑ x, Q.p x * g x := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,Q.total,one_mul,← mul_assoc]
    congr 1
    simp [chance,f,mul_sum,mul_ite]
  suffices ∑ x, P.p x * g x ≤ 0 by
    rw [← hprob] at this
    exact sub_nonpos.mp this
  apply prefix_linear _ _ (τ.prior A P) P.nonneg
  intro S hS hs
  have hh := sub_nonpos.mpr (chance_pm A (flat S hS) E ht m (rank_column τ P ht hS hs))
  rw [hprob] at hh
  simp only [flat,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at hh
  exact nonpos_of_mul_nonpos_right hh (inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hS)))

end Info.Scale
