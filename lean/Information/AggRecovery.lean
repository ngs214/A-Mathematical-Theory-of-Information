import Information.AggArea

noncomputable section
namespace Info.Agg
open Filter Topology Real Rank
open scoped Classical

variable {Ω A Y Z : Type} [Fintype Ω] {N d : ℕ}
variable {p : Rank.Law Ω} {X : Ω → A} {W : Ω → Y} {f : Y → Z}

def observed (s : Orders p X (f ∘ W) N) (t : Orders p X W N) (y : Values W)
    (x : Row X W y × Fin N) :=
  logb 2 ((s (imageY W f y)).rank (inc X W f y x.1,x.2) / (t y).rank x)

def approxL (hn : 0 < N) (s : Orders p X (f ∘ W) N) (t : Orders p X W N) (y : Values W) :=
  estimate ((post p X W y).pair (aux hn)) (observed s t y)

theorem trueL (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z)
    (hn : 0 < N) (y : Values W) (r : ℝ) (hr : 0 ≤ r) :
    L p X W f y r = estimate ((post p X W y).pair (aux hn))
      (fun x => truth p X W f y x.1) r := by
  rw [L_eq p X W f y hr,estimate,estimate,Rank.Law.pair_mean]
  simp only [Rank.Law.mean_const]

theorem conditional (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y)
    (hn : 0 < N) (g : ∀ y : Values W, Row X W y × Fin N → ℝ) :
    (obs p X W).mean (fun y => ((post p X W y).pair (aux hn)).mean (g y)) =
    (p.pair (aux hn)).mean (fun u => g (tag X W u.1).1 ((tag X W u.1).2,u.2)) := by
  simp only [Rank.Law.pair_mean]
  exact (disintegrate p X W (fun y i => (aux hn).mean (fun j => g y (i,j)))).symm

theorem price_bounds (hn : 0 < N) (s : Orders p X (f ∘ W) N) (t : Orders p X W N) :
    (obs p X W).mean (fun y => area (approxL hn s t y) (L p X W f y)) ≤
      (p.pair (aux hn)).mean (fun a => |err s t a|) ∧
    (obs p X W).mean (fun y => uniformError (approxL hn s t y) (L p X W f y)) ≤
      log 2 * (p.pair (aux hn)).mean (fun a => |err s t a|) := by
  have he : (p.pair (aux hn)).mean (fun a => |err s t a|) =
      (obs p X W).mean (fun y => ((post p X W y).pair (aux hn)).mean
        (fun x => |observed s t y x - truth p X W f y x.1|)) :=
    (conditional p X W hn (fun y x => |observed s t y x - truth p X W f y x.1|)).symm
  rw [he,← Rank.Law.mean_smul]
  constructor
  · apply Rank.Law.mean_mono
    intro y
    unfold area
    simp_rw [fun r : ℝ => trueL p X W f hn y (2^r) (by positivity)]
    exact area_bound _ _ _
  · apply Rank.Law.mean_mono
    intro y
    unfold uniformError
    simp_rw [fun r : Agg.W => trueL p X W f hn y r.val r.property.le]
    exact uniform_bound _ _ _

theorem price_finite (hn : 0 < N) (s : Orders p X (f ∘ W) N) (t : Orders p X W N)
    (hd : Fintype.card (Values X) ≤ d) :
    (obs p X W).mean (fun y => area (approxL hn s t y) (L p X W f y)) ≤
      logb 2 (2 * (h (d*N) / h N) - 1) := by
  have hb := excess hn s t (fun y => (row_size X _ y).trans hd) (fun y => (row_size X _ y).trans hd)
  rw [Rank.Law.mean_sub, Rank.Law.mean_const] at hb
  have he := (p.pair (aux hn)).jensen_exp (fun a => |err s t a|)
  have hp : (2:ℝ) ^ (p.pair (aux hn)).mean (fun a => |err s t a|) ≤
      2 * (h (d*N) / h N) - 1 := he.trans (by linarith)
  exact (price_bounds hn s t).1.trans
    ((le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) hp)).mpr hp)

/-- Corollary 9, estimates from arbitrary tie orders at every positive N. -/
theorem recovery (s : ∀ n, Orders p X (f ∘ W) (n+1)) (t : ∀ n, Orders p X W (n+1)) :
    Tendsto (fun n => (obs p X W).mean (fun y =>
      area (approxL (Nat.succ_pos n) (s n) (t n) y) (L p X W f y))) atTop (𝓝 0) ∧
    Tendsto (fun n => (obs p X W).mean (fun y =>
      uniformError (approxL (Nat.succ_pos n) (s n) (t n) y) (L p X W f y))) atTop (𝓝 0) := by
  have hl := paired_Lr s t (le_refl (1:ℝ))
  simp only [rpow_one] at hl
  constructor
  · exact squeeze_zero (fun _ => Rank.Law.mean_nonneg _ (fun _ => area_nonneg _ _))
      (fun n => (price_bounds (Nat.succ_pos n) (s n) (t n)).1) hl
  · apply squeeze_zero (fun _ => Rank.Law.mean_nonneg _ (fun _ => uniform_nonneg _ _))
      (fun n => (price_bounds (Nat.succ_pos n) (s n) (t n)).2)
    simpa only [mul_zero] using hl.const_mul (log 2)

theorem limit_saving (s : ∀ n, Orders p X (f ∘ W) (n+1)) (t : ∀ n, Orders p X W (n+1)) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean (saving (s n) (t n)))
      atTop (𝓝 (H p X (f ∘ W) - H p X W)) := by
  have hl := paired_Lr s t (le_refl (1:ℝ))
  simp only [rpow_one] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) _ hl
  intro n
  have he : H p X (f ∘ W) - H p X W =
      (p.pair (aux (Nat.succ_pos n))).mean (fun a => density p X (f ∘ W) X W a.1) := by
    rw [Rank.Law.pair_mean,H,H,← Rank.Law.mean_sub]
    apply congrArg p.mean
    funext u
    dsimp only
    rw [Rank.Law.mean_const,density,logb_div (prob_pos _ _ _ _).ne' (prob_pos _ _ _ _).ne']
    ring
  rw [he,← Rank.Law.mean_sub]
  exact absmean _ _

end Info.Agg
