import Information.ScalePrior
import Information.RankRange
import Information.RankMoving

/-! Strictness of the lower endpoint in measurement.tex:593–595. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale
open Info.Rank
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable (a : Rank.Law I) (b : Rank.Law J)

theorem rank_min_witness (ha : 1 < Fintype.card I) (hb : 1 < Fintype.card J)
    (s : Rank.Sorted (a.pair b).mass) (hs : ∀ x, Rank.G a x.1 * Rank.G b x.2 ≤ s.rank x) :
    ∃ x, Rank.G a x.1 * Rank.G b x.2 < s.rank x := by
  let i := (sort a.mass).ord.symm ⟨1,ha⟩
  let j := (sort b.mass).ord.symm ⟨1,hb⟩
  have ha1 : Rank.G a (winner a) = 1 := by simp [winner,Rank.G,Sorted.rank,idx]
  have hb1 : Rank.G b (winner b) = 1 := by simp [winner,Rank.G,Sorted.rank,idx]
  have ha2 : Rank.G a i = 2 := by norm_num [i,Rank.G,Sorted.rank,idx]
  have hb2 : Rank.G b j = 2 := by norm_num [j,Rank.G,Sorted.rank,idx]
  by_contra! h
  have he : (i,winner b) = (winner a,j) := by
    apply s.ord.injective
    apply idx_strict.injective
    change s.rank _ = s.rank _
    rw [le_antisymm (h _) (hs _),le_antisymm (h _) (hs _)]
    simp [ha1,hb1,ha2,hb2]
  have hw : i = winner a := congrArg Prod.fst he
  rw [hw,ha1] at ha2
  norm_num at ha2

theorem ranked_min_strict (ha : 1 < Fintype.card I) (hb : 1 < Fintype.card J)
    (f : ℝ → ℝ) (hf : Increasing f) (hft : ∀ u v, 0 < u → u < v → f u < f v) :
    (a.pair b).mean (fun x => f (Rank.G a x.1 * Rank.G b x.2)) <
      (a.pair b).mean (fun x => f (Rank.G (a.pair b) x)) := by
  obtain ⟨s,hs⟩ := rank_rectangle a b
  obtain ⟨x,hx⟩ := rank_min_witness a b ha hb s hs
  rw [← rank_eq _ s _ hf]
  exact Rank.Law.mean_strict _ (fun x => hf _ _ (mul_pos (Sorted.pos _ _) (Sorted.pos _ _)) (hs x))
    x (hft _ _ (mul_pos (Sorted.pos _ _) (Sorted.pos _ _)) hx)

theorem signed_min_strict (ha : 1 < Fintype.card I) (hb : 1 < Fintype.card J) {r : ℝ}
    (hr : r ≠ 0) :
    r * Rank.moment a (Rank.G a) r <
      r * (Rank.moment (a.pair b) (Rank.G (a.pair b)) r / Rank.moment b (Rank.G b) r) := by
  have h := ranked_min_strict a b ha hb _ (signed_pow_mono r) (signed_strict hr)
  rw [Rank.Law.mean_smul,Rank.Law.mean_smul,Rank.Law.pair_mean] at h
  rw [← mul_div_assoc,lt_div_iff₀ (Rank.moment_pos _ _),mul_assoc]
  refine lt_of_eq_of_lt ?_ h
  congr 1
  simp_rw [fun i j => mul_rpow ((sort a.mass).pos i).le ((sort b.mass).pos j).le (z:=r)]
  simp only [Rank.moment,Rank.Law.mean,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold Rank.G
  ring

theorem log_min_strict (ha : 1 < Fintype.card I) (hb : 1 < Fintype.card J) :
    a.mean (fun i => logb 2 (Rank.G a i)) <
      (a.pair b).mean (fun x => logb 2 (Rank.G (a.pair b) x)) -
      b.mean (fun j => logb 2 (Rank.G b j)) := by
  have h := ranked_min_strict a b ha hb _ Rank.log_mono
    (fun _ _ h1 h2 => logb_lt_logb one_lt_two h1 h2)
  rw [Rank.Law.pair_mean] at h
  simp_rw [fun i j => logb_mul (b:=2) ((sort a.mass).pos i).ne' ((sort b.mass).pos j).ne',
    Rank.Law.mean_add, Rank.Law.mean_const] at h
  rw [lt_sub_iff_add_lt]
  exact h

theorem min_increment_strict {F : Y → Type} [∀ y, Fintype (F y)]
    (P : Rank.Law Y) (A : ∀ y, Rank.Law (F y)) (r : ℝ)
    (y : Y) (hd : 1 < Fintype.card (F y)) (hb : 1 < Fintype.card J) :
    condCost P A r < Rank.increment P A b r := by
  by_cases hr : r = 0
  · subst r
    have hm := P.mean_strict (fun u => min_log (A u) b) y (log_min_strict (A y) b hd hb)
    rw [Rank.Law.mean_sub,Rank.Law.mean_const] at hm
    simpa [Rank.increment,Rank.C,condCost] using hm
  rw [Rank.increment_nonzero _ _ _ hr,condCost,if_neg hr]
  have hm := P.mean_strict (fun u => min_power (A u) b r) y (signed_min_strict (A y) b hd hb hr)
  rw [Rank.Law.mean_smul,Rank.Law.mean_smul] at hm
  exact signed_log_lt hr (P.mean_pos (fun _ => Rank.moment_pos _ _)) (Rank.ratio_pos _ _ _ _) hm

open Asymptotics

theorem log_linear_bound {H C : ℝ} {n : ℕ} (hn : 0 < n) (hc : C ≤ n)
    (hpos : 0 < H) (h : H ≤ C*n) :
    bits H / n ≤ 2*(bits n / n) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he := Rank.log_mono _ _ hpos (h.trans (mul_le_mul_of_nonneg_right hc hn'.le))
  rw [logb_mul hn'.ne' hn'.ne',← two_mul] at he
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hn'.le

theorem moving_uniform {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Chan) (t : ℝ), t < n →
      |Gamma W K t n - Chat W (words K n) ((n:ℝ)/(n-t)) / n| ≤ 2*(bits n / n) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (K+2))] with n hn hK
  intro W t ht
  obtain ⟨h1,h2⟩ := moving W K t hn ht
  rw [abs_of_nonneg h1]
  exact h2.trans (log_linear_bound hn hK (Rank.h_pos (words K n).pos) (harm_words_le hk hn))

theorem moving_bigO {K : ℝ} (hk : 0 ≤ K) (W : SeriesChan) (t : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, t n < n) :
    (fun n => Gamma (W n) K (t n) n - Chat (W n) (words K n) ((n:ℝ)/(n-t n)) / n)
      =O[atTop] (fun n => bits n / n) := by
  apply IsBigO.of_bound 2
  filter_upwards [moving_uniform hk,ht] with n hn h
  simp only [Real.norm_eq_abs]
  exact (hn _ _ h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

end Info.Scale
