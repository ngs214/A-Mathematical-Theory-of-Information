import Information.ScaleErasureLists
import Information.ScaleSpectrumRates

/-! Same-prior control in app_spectrum.tex:93–97. The rank orderings
    can include inputs of mass zero, so we restrict harmonic sums explicitly. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
variable {I : Type} [Fintype I] {w : I → ℝ}

theorem ranked_weight (s : Rank.Sorted w) (hw : ∀ i, 0 ≤ w i) (i : I) :
    s.rank i * w i ≤ ∑ j, w j := by
  rw [s.count,sum_mul]
  apply sum_le_sum
  intro j _
  split
  · next h => simpa using s.sorted h
  · simpa using hw j

theorem restricted_reciprocals (s : Rank.Sorted w) (S : Finset I) :
    ∑ i ∈ S, 1/s.rank i ≤ Rank.h S.card := by
  let u := Rank.sort (fun x : ↥S => -s.rank x.val)
  have hu (i : ↥S) : u.rank i ≤ s.rank i.val := by
    rw [u.count,s.count]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun j _ _ => by split <;> simp))
    rw [← sum_coe_sort S]
    apply sum_le_sum
    intro j _
    split
    · next h =>
      have hh : s.rank j.val ≤ s.rank i.val := neg_le_neg_iff.mp (u.sorted h)
      simp only [Rank.Sorted.rank,Rank.idx,add_le_add_iff_right,Nat.cast_le] at hh
      rw [if_pos (Fin.le_def.mpr hh)]
    · split <;> simp
  have he := u.reciprocal
  rw [Fintype.card_coe] at he
  rw [← he,← sum_coe_sort]
  exact sum_le_sum fun i _ => one_div_le_one_div_of_le (u.pos i) (hu i)

def activeInputs (P : Law I) := univ.filter fun x => 0 < P.p x
def supportSize (P : Law I) := (activeInputs P).card

theorem supportSize_pos (P : Law I) : 0 < supportSize P := by
  apply card_pos.mpr
  by_contra h
  have he (i : I) : P.p i = 0 := le_antisymm
    (le_of_not_gt fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩) (P.nonneg i)
  simpa [he] using P.total

theorem rank_log_gap {a b p w q t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hw : 0 < w) (hq : 0 < q)
    (hu : a*p ≤ 1) (hv : b*(p*w) ≤ q)
    (he : t < |bits (a/b) - bits (w/q)|) :
    p*w*(2:ℝ)^t ≤ 1/a*w + 1/b*q := by
  have hab := div_pos ha hb
  have hwq := div_pos hw hq
  unfold bits at he
  rcases lt_abs.mp he with h|h
  · rw [← logb_div hab.ne' hwq.ne', lt_logb_iff_rpow_lt one_lt_two (div_pos hab hwq)] at h
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ p*w*((a/b)/(w/q)) := mul_le_mul_of_nonneg_left h.le (mul_pos hp hw).le
      _ = (a*p)*(1/b*q) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hu
  · rw [neg_sub,← logb_div hwq.ne' hab.ne',lt_logb_iff_rpow_lt one_lt_two (div_pos hwq hab)] at h
    apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ p*w*((w/q)/(a/b)) := mul_le_mul_of_nonneg_left h.le (mul_pos hp hw).le
      _ = (b*(p*w)/q)*(1/a*w) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hq).mpr hv)

def disagreement (T U : Stat) (W : Chan) (P : Law W.X) (t : ℝ) :=
  chance W P fun x y => t < |bits (T W P x y) - bits (U W P x y)|

theorem deviation_bound (τ : Tie) (W : Chan) (P : Law W.X) (t : ℝ) :
    disagreement (rankRatio τ) likelihood W P t ≤ 2*Rank.h (supportSize P)/(2:ℝ)^t := by
  let S := activeInputs P
  let a := τ.prior W P
  let b := τ.posterior W P
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^t)).mpr
  unfold disagreement chance
  rw [← sum_subset (subset_univ S) (by
    intro x _ hx
    have hz : P.p x = 0 := le_antisymm (le_of_not_gt fun h =>
      hx (mem_filter.mpr ⟨mem_univ x,h⟩)) (P.nonneg _)
    simp [hz]),sum_mul]
  apply le_trans (b:=∑ x ∈ S, ∑ y, (1/a.rank x * (W.W x).p y + 1/(b y).rank x * out W P y))
  · apply sum_le_sum
    intro x hx
    rw [sum_mul]
    apply sum_le_sum
    intro y _
    have hp := (mem_filter.mp hx).2
    have hr : 0 ≤ 1/a.rank x * (W.W x).p y + 1/(b y).rank x * out W P y :=
      add_nonneg (mul_nonneg (one_div_pos.mpr (a.pos x)).le (Law.nonneg _ _))
        (mul_nonneg (one_div_pos.mpr ((b y).pos x)).le (out_nn _ _ _))
    split
    · next he =>
      rcases ((W.W x).nonneg y).eq_or_lt with hw|hw
      · simpa [← hw] using hr
      have hq := (mul_pos hp hw).trans_le (single_le_sum (f:=fun i => P.p i * (W.W i).p y)
        (fun i _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _)) (mem_univ x))
      exact rank_log_gap (a.pos _) ((b y).pos _) hp hw hq
        ((ranked_weight a P.nonneg x).trans_eq P.total)
        (ranked_weight (b y) (fun _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _)) x) he
    · simpa using hr
  simp only [sum_add_distrib,← mul_sum,Law.total,mul_one]
  rw [two_mul]
  refine add_le_add (restricted_reciprocals a S) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ y, Rank.h S.card * out W P y := sum_le_sum fun y _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (restricted_reciprocals (b y) S) (out_nn _ _ _)
    _ = _ := by rw [← mul_sum,out_total,mul_one];rfl

theorem cubic_bound (τ : Tie) (W : Chan) (P : Law W.X) {n : ℕ} (hn : 0 < n) :
    disagreement (rankRatio τ) likelihood W P (3*bits n) ≤ 2*Rank.h (supportSize P)/(n:ℝ)^3 := by
  have he := deviation_bound τ W P (3*bits n)
  have hh : 3*bits n = logb 2 ((n:ℝ)^3) := by rw [logb_pow,bits]; norm_num
  rwa [hh,rpow_logb zero_lt_two one_lt_two.ne' (by positivity),← hh] at he

end Info.Scale
