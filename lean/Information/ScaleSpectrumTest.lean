import Information.ScalePrefix

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {A : Chan} {t : ℝ}

theorem low_count (τ : Tie) (P : Law A.X) (ht : 1 < t) :
    ((univ.filter (fun x => (τ.prior A P).rank x < t)).card:ℝ) ≤ (⌈t⌉₊:ℝ) - 1 := by
  have hh : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans ht)
  apply rank_count (τ.prior A P) (sub_nonneg.mpr (Nat.one_le_cast.mpr hh))
  intro x hx
  have h := (mem_filter.mp hx).2.trans_le (Nat.le_ceil t)
  unfold Rank.Sorted.rank Rank.idx at *
  have he : ((τ.prior A P).ord x).val + 1 < ⌈t⌉₊ := by exact_mod_cast h
  have he' : ((τ.prior A P).ord x).val + 1 + 1 ≤ ⌈t⌉₊ := he
  apply le_sub_iff_add_le.mpr
  exact_mod_cast he'

theorem rank_upper_test (τ : Tie) (A : Chan) (ht : 1 < t) (m : ℕ+) :
    pm A m ≤ bestTest (rankRatio τ) A t + ((⌈t⌉₊:ℝ)-1) / m.val := by
  obtain ⟨e,d,he⟩ := (pm_best A m).1
  let S := univ.image e
  have hs : S.Nonempty := univ_nonempty.image e
  let P := flat S hs
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let b := τ.posterior A P
  let s := τ.prior A P
  let z (y : A.Y) := (b y).ord.symm ⟨0,Fintype.card_pos⟩
  have hbest (x : A.X) (y : A.Y) :
      P.p x * (A.W x).p y ≤ P.p (z y) * (A.W (z y)).p y := by
    apply (b y).sorted
    simp [z,Fin.le_def]
  let u (x : A.X) (y : A.Y) := if t ≤ rankRatio τ A P x y then P.p x * (A.W x).p y else 0
  let v (x : A.X) (y : A.Y) := if s.rank x < t then (A.W x).p y else 0
  have hu (x : A.X) (y : A.Y) : 0 ≤ u x y := by
    unfold u; split; exact mul_nonneg (P.nonneg x) (Law.nonneg _ _); exact le_rfl
  have hv (x : A.X) (y : A.Y) : 0 ≤ v x y := by
    unfold v; split; exact Law.nonneg _ _; exact le_rfl
  have bound (y : A.Y) : (A.W (e (d y))).p y ≤
      (S.card:ℝ) * (∑ x, u x y) + ∑ x, v x y := by
    have hx : P.p (e (d y)) = (S.card:ℝ)⁻¹ :=
      if_pos (mem_image_of_mem _ (mem_univ _))
    have hg := mul_le_mul_of_nonneg_left (hbest (e (d y)) y) hp.le
    rw [hx,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hg
    have hz : (b y).rank (z y) = 1 := by simp [z,Rank.Sorted.rank,Rank.idx]
    rcases lt_or_ge (s.rank (z y)) t with h|h
    · apply le_add_of_nonneg_of_le (mul_nonneg hp.le (sum_nonneg fun x _ => hu x y))
      apply le_trans _ (single_le_sum (f:=fun x => v x y) (fun x _ => hv x y) (mem_univ (z y)))
      simp only [v,if_pos h]
      refine hg.trans ?_
      rw [← mul_assoc]
      apply mul_le_of_le_one_left (Law.nonneg _ _)
      simp only [P,flat]
      split
      · exact (mul_inv_cancel₀ hp.ne').le
      · simp
    · apply le_add_of_le_of_nonneg _ (sum_nonneg fun x _ => hv x y)
      apply hg.trans
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply le_trans _ (single_le_sum (f:=fun x => u x y) (fun x _ => hu x y) (mem_univ (z y)))
      have ht : t ≤ rankRatio τ A P (z y) y := by
        change t ≤ s.rank (z y) / (b y).rank (z y)
        rwa [hz,div_one]
      exact (if_pos ht).ge
  have hs' := sum_le_sum (s:=univ) fun y _ => bound y
  rw [sum_add_distrib,← mul_sum,sum_comm (f:=fun y x => u x y),sum_comm (f:=fun y x => v x y)] at hs'
  have hv' : (∑ x, ∑ y, v x y) ≤ ((⌈t⌉₊:ℝ)-1) := by
    simp only [v,← ite_sum_zero,Law.total,sum_boole]
    exact low_count τ P ht
  have hu' : (∑ x, ∑ y, u x y) ≤ bestTest (rankRatio τ) A t := test_le_best _ _ _ _
  have hm : (S.card:ℝ) ≤ m.val :=
    Nat.cast_le.mpr (card_image_le.trans_eq (card_univ.trans (Fintype.card_fin _)))
  have hg := hs'.trans (add_le_add (mul_le_mul hm hu' (sum_nonneg fun x _ =>
    sum_nonneg fun y _ => hu x y) (Nat.cast_nonneg _)) hv')
  rw [he,hit,div_le_iff₀ (Nat.cast_pos.mpr m.pos),add_mul,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr m.pos).ne',mul_comm (bestTest _ _ _)]
  exact hg

def TestInequalities (T : Stat) : Prop :=
  ∀ (A : Chan) {t : ℝ}, 1 < t → ∀ m : ℕ+,
    bestTest T A t * (1-1/t)^(m.val-1) ≤ pm A m ∧ pm A m ≤ bestTest T A t + t/m.val

theorem two_tests (τ : Tie) :
    TestInequalities likelihood ∧ TestInequalities (rankRatio τ) ∧
    ∀ (A : Chan) {t : ℝ}, 1 < t → ∀ m : ℕ+,
      pm A m ≤ bestTest (rankRatio τ) A t + ((⌈t⌉₊:ℝ)-1)/m.val := by
  refine ⟨fun A _ ht m => ⟨likelihood_lower A ht m,likelihood_upper A ht m⟩,?_,
    fun A _ ht m => rank_upper_test τ A ht m⟩
  intro A t ht m
  refine ⟨rank_lower_test τ A ht m,(rank_upper_test τ A ht m).trans ?_⟩
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht.le)]

end Info.Scale
