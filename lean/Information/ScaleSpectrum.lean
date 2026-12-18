import Information.ScaleTestRates

/-! C11 without assumptions on growth of the alphabets. Both spectra
use strict inequalities, arbitrarily varying priors and extended reals. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

abbrev Priors (A : SeriesChan) := ∀ n, Law (A n).X
variable {A : SeriesChan} {T : Stat} {r s : ℝ}
def below (T : Stat) (P : Priors A) (r : ℝ) (n : ℕ) :=
  chance (A n) (P n) fun x y => bits (T (A n) (P n) x y) / n < r
def above (T : Stat) (P : Priors A) (r : ℝ) (n : ℕ) :=
  chance (A n) (P n) fun x y => r < bits (T (A n) (P n) x y) / n

def lowSpec (T : Stat) (P : Priors A) : EReal :=
  ⨆ r : {r : ℝ // Tendsto (below T P r) atTop (𝓝 0)}, (r.val:EReal)
def highSpec (T : Stat) (P : Priors A) : EReal :=
  ⨅ r : {r : ℝ // Tendsto (above T P r) atTop (𝓝 0)}, (r.val:EReal)

def lowSup (T : Stat) (A : SeriesChan) := ⨆ P : Priors A, lowSpec T P
def highSup (T : Stat) (A : SeriesChan) := ⨆ P : Priors A, highSpec T P

def Positive (T : Stat) := ∀ (W : Chan) (P : Law W.X) x y, 0 < P.p x → 0 < (W.W x).p y → 0 < T W P x y
def Neutral (T : Stat) := ∀ (W : Chan) x y, 0 < (W.W x).p y → T W (Law.pure x) x y = 1

theorem likelihood_pos : Positive likelihood := by
  intro W P x y hx hy
  apply div_pos hy
  exact (mul_pos hx hy).trans_le (single_le_sum (f:=fun i => P.p i * (W.W i).p y)
    (fun i _ => mul_nonneg (P.nonneg i) (Law.nonneg _ _)) (mem_univ x))

theorem likelihood_neutral : Neutral likelihood := by
  intro W x y hy
  simp [likelihood,out,Law.pure,ite_mul,hy.ne']

theorem ratio_pos (τ : Tie) : Positive (rankRatio τ) :=
  fun _ _ x _ _ _ => div_pos (Rank.Sorted.pos _ x) (Rank.Sorted.pos _ x)

theorem single_first {X : Type} [Fintype X] {w : X → ℝ} (o : Rank.Sorted w)
    {x : X} (h : ∀ i, w x ≤ w i → i = x) : o.rank x = 1 := by
  rw [o.count,sum_eq_single x]
  · simp
  · intro i _ hi
    exact if_neg fun h' => hi (h i (o.sorted h'))
  · simp

theorem ratio_neutral (τ : Tie) : Neutral (rankRatio τ) := by
  intro W x y hy
  have hp : (τ.prior W (Law.pure x)).rank x = 1 := by
    apply single_first
    intro i h
    by_cases hi : x = i
    · exact hi.symm
    · simp [Law.pure,hi] at h
      linarith
  have hq : (τ.posterior W (Law.pure x) y).rank x = 1 := by
    apply single_first
    intro i h
    by_cases hi : x = i
    · exact hi.symm
    · simp [Law.pure,hi] at h
      exact ((not_le_of_gt hy) h).elim
  rw [rankRatio,hp,hq,div_one]

theorem chance_mono (W : Chan) (P : Law W.X) {E F : W.X → W.Y → Prop}
    (h : ∀ x y, 0 < P.p x → 0 < (W.W x).p y → E x y → F x y) :
    chance W P E ≤ chance W P F := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rcases (P.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  rcases ((W.W x).nonneg y).eq_or_lt with hy|hy
  · simp [← hy]
  by_cases he : E x y
  · simp [he,h x y hx hy he]
  · simp only [if_neg he]
    split
    · exact (mul_pos hx hy).le
    · exact le_rfl

theorem chance_not (W : Chan) (P : Law W.X) (E : W.X → W.Y → Prop) :
    chance W P (fun x y => ¬ E x y) = 1 - chance W P E := by
  apply eq_sub_of_add_eq
  unfold chance
  rw [← sum_add_distrib,← P.total]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  conv_rhs => rw [← mul_one (P.p x),← (W.W x).total,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : E x y <;> simp [h]

theorem below_eq (h : Positive T) (P : Priors A) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    below T P r n = 1 - testProb T (A n) (P n) ((2:ℝ)^((n:ℝ)*r)) := by
  unfold below testProb
  rw [← chance_not]
  have he (x : (A n).X) (y : (A n).Y) (hx : 0 < (P n).p x) (hy : 0 < ((A n).W x).p y) :
      bits (T (A n) (P n) x y) / n < r ↔ ¬ (2:ℝ)^((n:ℝ)*r) ≤ T (A n) (P n) x y := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (h _ _ _ _ hx hy),not_le,
      div_lt_iff₀ (Nat.cast_pos.mpr hn),mul_comm r,bits]
  exact le_antisymm (chance_mono _ _ (fun x y hx hy => (he x y hx hy).mp))
    (chance_mono _ _ (fun x y hx hy => (he x y hx hy).mpr))

theorem above_hi (h : Positive T) (P : Priors A) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    above T P r n ≤ Btest T A r n := by
  apply le_trans _ (test_le_best T (A n) (P n) _)
  apply chance_mono
  intro x y hx hy he
  rw [← Real.le_logb_iff_rpow_le one_lt_two (h _ _ _ _ hx hy),mul_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp he |>.le

theorem above_lo (h : Positive T) (P : Priors A) (hr : r < s) {n : ℕ} (hn : 0 < n) :
    testProb T (A n) (P n) ((2:ℝ)^((n:ℝ)*s)) ≤ above T P r n := by
  apply chance_mono
  intro x y hx hy he
  rw [← Real.le_logb_iff_rpow_le one_lt_two (h _ _ _ _ hx hy),mul_comm] at he
  exact hr.trans_le ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr he)

theorem approx_prior (T : Stat) (A : SeriesChan) (r : ℝ) :
    ∃ P : Priors A, ∀ n, Btest T A r n ≤
      testProb T (A n) (P n) ((2:ℝ)^((n:ℝ)*r)) + 1/((n:ℝ)+1) := by
  have h (n : ℕ) : ∃ Q, Btest T A r n ≤
      testProb T (A n) Q ((2:ℝ)^((n:ℝ)*r)) + 1/((n:ℝ)+1) := by
    obtain ⟨x,⟨q,rfl⟩,hx⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty (fun p => testProb T (A n) p ((2:ℝ)^((n:ℝ)*r))))
      (show Btest T A r n - 1/((n:ℝ)+1) < Btest T A r n from sub_lt_self _ (by positivity))
    exact ⟨q,(sub_lt_iff_lt_add.mp hx).le⟩
  choose P hp using h
  exact ⟨P,hp⟩

theorem gap_decay : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem spectra_nn (h : Neutral T) (A : SeriesChan) : 0 ≤ lowSup T A ∧ 0 ≤ highSup T A := by
  let P : Priors A := fun n => Law.pure (Classical.choice (A n).nx)
  have hz (n : ℕ) (x : (A n).X) (y : (A n).Y) (hx : 0 < (P n).p x) (hy : 0 < ((A n).W x).p y) :
      bits (T (A n) (P n) x y) / n = 0 := by
    have he : Classical.choice (A n).nx = x := by
      by_contra hh
      simp [P,Law.pure,hh] at hx
    simp [P,he,h (A n) x y hy,bits]
  have hb : Tendsto (below T P 0) atTop (𝓝 0) := by
    have he (n : ℕ) : below T P 0 n = 0 := by
      apply le_antisymm _ (chance_unit _ _ _).1
      apply le_trans (chance_mono (A n) (P n) (F:=fun _ _ => False) ?_) (by simp [chance])
      exact fun x y hx hy => not_lt_of_ge (hz n x y hx hy).ge
    simpa only [show below T P 0 = _ from funext he] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  constructor
  · rw [← EReal.coe_zero]
    exact le_trans (le_iSup (fun r : {r : ℝ // Tendsto (below T P r) atTop (𝓝 0)} =>
      (r.val:EReal)) ⟨0,hb⟩) (le_iSup (lowSpec T (A:=A)) P)
  · apply le_trans _ (le_iSup (highSpec T (A:=A)) P)
    apply le_iInf
    rintro ⟨u,hu⟩
    rw [← EReal.coe_zero,EReal.coe_le_coe_iff]
    by_contra! hn
    obtain ⟨n,hn'⟩ := (hu.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
    have hm := chance_mono (A n) (P n) (E:=fun _ _ => True)
      (F:=fun x y => u < bits (T (A n) (P n) x y) / n)
      (fun x y hx hy _ => hn.trans_eq (hz n x y hx hy).symm)
    exact not_lt_of_ge (by simpa [chance,above,← mul_sum,Law.total] using hm) hn'

end Info.Scale
