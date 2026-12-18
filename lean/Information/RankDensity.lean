import Information.RankLaw

/-! T4. For one arbitrary observation we first compute the conditional defect
    moment exactly. The comparison is always on Ω × Fin N, including for different
    target variables and any fixed tie resolutions. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Ω A B Y Z : Type} [Fintype I] [Fintype Ω] {N d : ℕ}

def aux (hn : 0 < N) : Law (Fin N) where
  mass j := (1 / idx j) / h N
  pos j := div_pos (one_div_pos.mpr (idx_pos j)) (h_pos hn)
  total := by rw [← sum_div, ← h_eq, div_self (h_pos hn).ne']

def defect (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :=
  logb 2 (idx x.2 / q x.1 / s.rank x)

lemma defect_nonneg (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :
    0 ≤ defect q s x :=
  logb_nonneg (by norm_num) ((one_le_div (s.pos x)).mpr (schedule q s x))

/-- priority and the posterior pair mass have precisely the same weak order. -/
lemma priority_iff (q : Law I) (hn : 0 < N) (x y : I × Fin N) :
    priority q N x ≤ priority q N y ↔ (q.pair (aux hn)) x ≤ (q.pair (aux hn)) y := by
  simp only [Law.pair, aux, ← mul_div_assoc, mul_one, priority]
  exact (div_le_div_iff_of_pos_right (h_pos hn)).symm

theorem defect_moment (q : Law I) (hn : 0 < N) (s : Sorted (priority q N)) :
    (q.pair (aux hn)).mean (fun x => (2:ℝ) ^ defect q s x) =
    h (Fintype.card I * N) / h N := by
  have he := s.reciprocal
  rw [Fintype.card_prod, Fintype.card_fin] at he
  rw [← he, sum_div, Law.mean]
  refine sum_congr rfl fun x _ => ?_
  have hp := q.pos x.1
  have hj := idx_pos x.2
  have hr := s.pos x
  have hh := h_pos hn
  rw [defect, rpow_logb (by norm_num) (by norm_num) (by positivity)]
  simp only [Law.pair, aux]
  field_simp
  ring

variable (p : Law Ω) (X : Ω → A) (W : Ω → Y)

/-- One arbitrary rank permutation for each observed value. -/
abbrev Orders (N : ℕ) := ∀ y : Values W, Sorted (priority (post p X W y) N)
def orders (N : ℕ) : Orders p X W N := fun _ => sort _

variable {p X W}
def R (s : Orders p X W N) (a : Ω × Fin N) :=
  let t := tag X W a.1
  (s t.1).rank (t.2, a.2)

def prob (p : Law Ω) (X : Ω → A) (W : Ω → Y) (a : Ω) :=
  (post p X W (tag X W a).1) (tag X W a).2

def D (s : Orders p X W N) (a : Ω × Fin N) :=
  let t := tag X W a.1
  defect (post p X W t.1) (s t.1) (t.2, a.2)

lemma R_pos (s : Orders p X W N) (a : Ω × Fin N) : 0 < R s a := Sorted.pos _ _
lemma prob_pos (p : Law Ω) (X : Ω → A) (W : Ω → Y) (u : Ω) :
    0 < prob p X W u := Law.pos _ _
lemma D_nonneg (s : Orders p X W N) (a : Ω × Fin N) : 0 ≤ D s a := defect_nonneg _ _ _

lemma D_eq (s : Orders p X W N) (a : Ω × Fin N) :
    D s a = logb 2 (idx a.2) - logb 2 (prob p X W a.1) - logb 2 (R s a) := by
  change logb 2 (idx a.2 / prob p X W a.1 / R s a) = _
  have hj := idx_pos a.2
  have hp := prob_pos p X W a.1
  rw [logb_div (by positivity) (R_pos s a).ne', logb_div hj.ne' hp.ne']

abbrev SupportLe (X : Ω → A) (W : Ω → Y) (d : ℕ) :=
  ∀ y : Values W, Fintype.card (Row X W y) ≤ d

lemma D_moment (hn : 0 < N) (s : Orders p X W N) :
    (p.pair (aux hn)).mean (fun a => (2:ℝ) ^ D s a) =
      (obs p X W).mean (fun y => h (Fintype.card (Row X W y) * N) / h N) := by
  rw [Law.pair_mean]
  refine (disintegrate p X W (fun y i =>
    (aux hn).mean (fun j => (2:ℝ) ^ defect (post p X W y) (s y) (i,j)))).trans ?_
  apply congrArg (obs p X W).mean
  funext y
  exact ((Law.pair_mean _ _ (fun x => (2:ℝ) ^ defect (post p X W y) (s y) x)).symm).trans
    (defect_moment _ _ _)

lemma D_bound (hn : 0 < N) (s : Orders p X W N) (hd : SupportLe X W d) :
    (p.pair (aux hn)).mean (fun a => (2:ℝ) ^ D s a) ≤ h (d*N) / h N := by
  rw [D_moment]
  exact ((obs p X W).mean_mono (fun y =>
    div_le_div_of_nonneg_right (h_mono (Nat.mul_le_mul_right N (hd y))) (h_pos hn).le)).trans_eq
    ((obs p X W).mean_const _)

variable {U : Ω → B} {V : Ω → Z}

def saving (s : Orders p X W N) (t : Orders p U V N) (a : Ω × Fin N) :=
  logb 2 (R s a / R t a)

def density (p : Law Ω) (X : Ω → A) (W : Ω → Y) (U : Ω → B) (V : Ω → Z) (u : Ω) :=
  logb 2 (prob p U V u / prob p X W u)

def err (s : Orders p X W N) (t : Orders p U V N) (a : Ω × Fin N) :=
  saving s t a - density p X W U V a.1

lemma err_eq (s : Orders p X W N) (t : Orders p U V N) (a : Ω × Fin N) :
    err s t a = D t a - D s a := by
  rw [err, saving, density, D_eq, D_eq, logb_div (R_pos s a).ne' (R_pos t a).ne',
    logb_div (prob_pos p U V a.1).ne' (prob_pos p X W a.1).ne']
  ring

lemma abs_excess {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2:ℝ)^|a-b| - 1 ≤ (2:ℝ)^a + (2:ℝ)^b - 2 := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ha,
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (sub_le_self b ha)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb,
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (sub_le_self a hb)]

theorem excess (hn : 0 < N) (s : Orders p X W N) (t : Orders p U V N)
    (hs : SupportLe X W d) (ht : SupportLe U V d) :
    (p.pair (aux hn)).mean (fun a => (2:ℝ)^|err s t a| - 1) ≤ 2 * (h (d*N) / h N - 1) := by
  let P := p.pair (aux hn)
  calc
    _ ≤ P.mean (fun a => (2:ℝ)^D t a + (2:ℝ)^D s a - 2) := by
      apply Law.mean_mono
      intro a
      rw [err_eq]
      exact abs_excess (D_nonneg t a) (D_nonneg s a)
    _ ≤ _ := by
      rw [Law.mean_sub, Law.mean_add, Law.mean_const]
      unfold P
      linarith [D_bound hn s hs, D_bound hn t ht]

lemma h_ratio (hn : 0 < N) (hd : 0 < d) :
    2 * (h (d*N) / h N - 1) ≤ 2 * log d / h N := by
  rw [mul_div_assoc, div_sub_one (h_pos hn).ne']
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h_diff hn hd) (h_pos hn).le)
    (by norm_num)

lemma pos_card (p : Law Ω) (X : Ω → A) : 0 < Fintype.card (Values X) := by
  by_contra! h0
  haveI : IsEmpty (Values X) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
  haveI : IsEmpty Ω := ⟨fun u => isEmptyElim (⟨X u,u,rfl⟩ : Values X)⟩
  simpa using p.total

/-- T4, finite length with the same auxiliary draw and the exact log base. -/
theorem paired_ranks (hn : 0 < N) (s : Orders p X W N) {V : Ω → Z} (t : Orders p X V N)
    (hd : Fintype.card (Values X) ≤ d) :
    (p.pair (aux hn)).mean (fun a => (2:ℝ)^|err s t a| - 1) ≤
      2 * ((2:ℝ) ^ logb 2 (h (d*N) / h N) - 1) ∧
    2 * ((2:ℝ) ^ logb 2 (h (d*N) / h N) - 1) ≤ 2 * log d / h N := by
  have hp := lt_of_lt_of_le (pos_card p X) hd
  rw [rpow_logb (by norm_num) (by norm_num) (div_pos (h_pos (Nat.mul_pos hp hn)) (h_pos hn))]
  exact ⟨excess hn s t (fun y => (row_size X W y).trans hd)
    (fun z => (row_size X V z).trans hd), h_ratio hn hp⟩

/-- A global power bound, with an explicit finite constant valid for any real r ≥ 1. -/
lemma power_excess {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → u^r ≤ C * ((2:ℝ)^u - 1) := by
  have lr : 0 < r := lt_of_lt_of_le one_pos hr
  have l2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max (1 / log 2) (2 * (r / log 2)^r), by positivity, fun u hu => ?_⟩
  have ex : 0 ≤ (2:ℝ)^u - 1 := sub_nonneg.mpr (one_le_rpow (by norm_num) hu)
  rcases le_total u 1 with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ex)
    rcases hu.eq_or_lt with e|lt
    · subst u
      simp [zero_rpow lr.ne']
    have h1 := rpow_le_rpow_of_exponent_ge lt h hr
    rw [rpow_one] at h1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ l2, rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right h1 l2.le).trans (by linarith [add_one_le_exp (log 2 * u)])
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ex)
    have h1 : u ≤ (r / log 2) * exp (log 2 * u / r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ l2, mul_comm r]
      nlinarith [((div_le_iff₀ lr).mp (le_trans (le_add_of_nonneg_right zero_le_one)
        (add_one_le_exp (log 2 * u / r))))]
    have h2 := rpow_le_rpow hu h1 lr.le
    rw [mul_rpow (by positivity) (by positivity), ← exp_mul, div_mul_cancel₀ _ lr.ne',
      ← rpow_def_of_pos (by norm_num)] at h2
    have h3 := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
    rw [rpow_one] at h3
    refine h2.trans ?_
    rw [mul_assoc, mul_comm (2:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- N = n + 1 samples all positive cutoffs. The sequence of tie orders is arbitrary. -/
theorem paired_Lr (s : ∀ n, Orders p X W (n+1)) (t : ∀ n, Orders p U V (n+1))
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean
      (fun a => |err (s n) (t n) a|^r)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := power_excess hr
  let m := max (Fintype.card (Values X)) (Fintype.card (Values U))
  have hm : 0 < m := lt_of_lt_of_le (pos_card p X) (le_max_left _ _)
  have lim : Tendsto (fun n => C * (2 * log m / h (n+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_const_nhds (x := 2 * log m) |>.div_atTop (h_lim.comp (tendsto_add_atTop_nat 1)))
  refine squeeze_zero (fun n => Law.mean_nonneg _ (fun a => by positivity)) (fun n => ?_) lim
  refine (Law.mean_mono _ (fun a => hb _ (abs_nonneg (err (s n) (t n) a)))).trans ?_
  rw [Law.mean_smul]
  exact mul_le_mul_of_nonneg_left
    ((excess (Nat.succ_pos n) (s n) (t n)
      (fun y => (row_size X W y).trans (le_max_left _ _))
      (fun z => (row_size U V z).trans (le_max_right _ _))).trans (h_ratio (Nat.succ_pos n) hm)) hC

end Info.Rank
