import Information.AggPosterior
noncomputable section
open Real Filter Topology Finset
open scoped Classical
namespace Info.Agg
open Rank

variable {Ω A Y Z : Type} [Fintype Ω] {N : ℕ}
variable {p : Rank.Law Ω} {X : Ω → A} {W : Ω → Y} {f : Y → Z}

theorem rank_compact (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i, |truth p X W f y i| ≤ M) ∧
    ∀ N (s : Orders p X (f ∘ W) N) (t : Orders p X W N) x,
      |observed s t y x| ≤ M := by
  let g := fun i => |logb 2 (post p X W y i)| + |logb 2 (coarse p X W f y i)|
  have hg : ∀ i, 0 ≤ g i := fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hi : ∀ i, g i ≤ ∑ j, g j := fun i =>
    single_le_sum (f := g) (fun i _ => hg i) (mem_univ i)
  refine ⟨∑ i, g i,sum_nonneg (fun i _ => hg i),?_,?_⟩
  · intro i
    apply le_trans _ (hi i)
    rw [truth,logb_div ((post p X W y).pos i).ne' (coarse_pos _ _ _ _ _ _).ne']
    exact abs_sub _ _
  intro N s t x
  obtain ⟨a,b⟩ := ratio_range s t y x
  have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ((post p X W y).pos x.1) a
  have k := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    ((post p X W y).pos x.1 |>.trans_le a) b
  rw [logb_rpow (by norm_num) (by norm_num)] at e
  rw [logb_rpow (by norm_num) (by norm_num),one_div,logb_inv] at k
  apply le_trans _ (hi x.1)
  unfold g
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (logb 2 (post p X W y x.1)),abs_nonneg (logb 2 (coarse p X W f y x.1))]
  · linarith [neg_abs_le (logb 2 (coarse p X W f y x.1)),abs_nonneg (logb 2 (post p X W y x.1))]

theorem exp_lip {M u v : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |exp u - exp v| ≤ exp M * |u-v| := by
  have aux (a b : ℝ) (h : a ≤ M) : exp a - exp b ≤ exp M * |a-b| := by
    have hk := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at hk
    have hl : exp a * (a-b) ≤ exp M * |a-b| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos a).le).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (abs_nonneg _))
    linarith
  exact abs_sub_le_iff.mpr ⟨aux u v hu,by rw [abs_sub_comm u]; exact aux v u hv⟩

theorem power_lip {M r u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (C : ℝ)
    (hc : |log 2 * (r-1)| ≤ C) :
    |(2:ℝ)^((r-1)*u) - (2:ℝ)^((r-1)*v)| ≤ exp (C*M)*C*|u-v| := by
  have e (x : ℝ) (hx : |x| ≤ M) : log 2 * (r-1)*x ≤ C*M := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hc hx (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← mul_assoc,← mul_assoc]
  apply (exp_lip (e _ hu) (e _ hv)).trans
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (exp_pos _).le

def conditionalMoment (hn : 0 < N) (s : Orders p X (f ∘ W) N) (t : Orders p X W N)
    (y : Values W) (r : ℝ) :=
  ((post p X W y).pair (aux hn)).mean (fun x => (2:ℝ)^((r-1)*observed s t y x))

theorem price_moments (s : ∀ n, Orders p X (f ∘ W) (n+1)) (t : ∀ n, Orders p X W (n+1))
    (y : Values W) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun n => conditionalMoment (Nat.succ_pos n) (s n) (t n) y)
      (powerLimit p X W f y) atTop (Set.Icc a b) := by
  obtain ⟨M,hM,ht,ho⟩ := rank_compact p X W f y
  let C := log 2 * (|b|+1)
  have hc (r : ℝ) (hr : r ∈ Set.Icc a b) : |log 2 * (r-1)| ≤ C := by
    rw [abs_mul,abs_of_pos (log_pos (by norm_num : (1:ℝ)<2))]
    apply mul_le_mul_of_nonneg_left _ (log_pos (by norm_num)).le
    have hh : |r| ≤ |b| := (abs_of_pos (ha.trans_le hr.1)).le.trans (hr.2.trans (le_abs_self _))
    exact (abs_sub _ _).trans (add_le_add hh (abs_one.le))
  have lim := (row_L1 s t y).const_mul (exp (C*M)*C)
  rw [mul_zero] at lim
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn
  intro r hr
  rw [Real.dist_eq,abs_sub_comm,power_limit_eq _ _ _ _ _ (ha.trans_le hr.1)]
  let q := (post p X W y).pair (aux (Nat.succ_pos n))
  have he : (post p X W y).mean (fun i => (2:ℝ)^((r-1)*truth p X W f y i)) =
      q.mean (fun x => (2:ℝ)^((r-1)*truth p X W f y x.1)) := by
    simp only [q,Rank.Law.pair_mean,Rank.Law.mean_const]
  rw [he,conditionalMoment,← Rank.Law.mean_sub]
  apply lt_of_le_of_lt _ hn
  apply (absmean _ _).trans
  rw [← Rank.Law.mean_smul]
  exact Rank.Law.mean_mono _ fun x => power_lip (ho _ (s n) (t n) x) (ht x.1) _ (hc r hr)

end Info.Agg
