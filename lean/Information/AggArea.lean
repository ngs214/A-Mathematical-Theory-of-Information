import Information.AggPrice
import Information.RankChain

noncomputable section
namespace Info.Agg
open Filter Topology Real MeasureTheory Rank
open scoped Classical

def area (f g : ℝ → ℝ) := ∫ t : ℝ, |f ((2:ℝ)^t) - g ((2:ℝ)^t)|
def uniformError (f g : ℝ → ℝ) :=
  sSup (Set.range (fun s : W => |f s.val - g s.val|))

variable {Ω I : Type} [Fintype Ω] [Fintype I]

def estimate (p : Rank.Law Ω) (U : Ω → ℝ) (s : ℝ) := p.mean (fun x => psi s (U x))

theorem absmean (p : Rank.Law Ω) (g : Ω → ℝ) :
    |p.mean g| ≤ p.mean (fun x => |g x|) := by
  unfold Rank.Law.mean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun x _ => by rw [abs_mul,abs_of_pos (p.pos x)]

theorem uniform_nonneg (f g : ℝ → ℝ) : 0 ≤ uniformError f g :=
  Real.sSup_nonneg (by rintro _ ⟨x,rfl⟩; exact abs_nonneg _)

theorem area_nonneg (f g : ℝ → ℝ) : 0 ≤ area f g :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem uniform_bound (p : Rank.Law Ω) (U V : Ω → ℝ) :
    uniformError (estimate p V) (estimate p U) ≤ log 2 * p.mean (fun x => |V x - U x|) := by
  apply csSup_le
  · exact ⟨_,unit,rfl⟩
  rintro _ ⟨s,rfl⟩
  dsimp only
  rw [estimate,estimate,← Rank.Law.mean_sub,← Rank.Law.mean_smul]
  apply (absmean _ _).trans
  apply Rank.Law.mean_mono
  intro x
  rw [abs_sub_comm (V x)]
  exact psi_lipschitz _ _ s.property.le

theorem area_aux (p : Rank.Law Ω) (U V : Ω → ℝ) :
    Integrable (fun t : ℝ => estimate p V ((2:ℝ)^t) - estimate p U ((2:ℝ)^t)) ∧
    (∫ t : ℝ, estimate p V ((2:ℝ)^t) - estimate p U ((2:ℝ)^t)) = p.mean (fun x => U x - V x) := by
  let g := fun x (t : ℝ) => p x * (psi ((2:ℝ)^t) (V x) - psi ((2:ℝ)^t) (U x))
  have h : ∀ x ∈ Finset.univ, Integrable (g x) := fun x _ => (signed _ _).1.const_mul _
  have he : (fun t : ℝ => estimate p V ((2:ℝ)^t) - estimate p U ((2:ℝ)^t)) =
      fun t => ∑ x, g x t := by
    funext t
    rw [estimate,estimate,← Rank.Law.mean_sub]
    rfl
  rw [he]
  refine ⟨integrable_finset_sum _ h,?_⟩
  rw [integral_finset_sum _ h,Rank.Law.mean]
  apply Finset.sum_congr rfl
  intro x _
  unfold g
  rw [integral_const_mul,(signed _ _).2]

theorem area_bound (p : Rank.Law Ω) (U V : Ω → ℝ) :
    area (estimate p V) (estimate p U) ≤ p.mean (fun x => |V x - U x|) := by
  let g := fun x (t : ℝ) => p x * |psi ((2:ℝ)^t) (V x) - psi ((2:ℝ)^t) (U x)|
  have h : ∀ x ∈ Finset.univ, Integrable (g x) := fun x _ => (signed _ _).1.abs.const_mul _
  apply (integral_mono (area_aux p U V).1.abs (integrable_finset_sum _ h) ?_).trans_eq
  · rw [integral_finset_sum _ h,Rank.Law.mean]
    apply Finset.sum_congr rfl
    intro x _
    unfold g
    rw [integral_const_mul,isometry,abs_sub_comm]
  · intro t
    dsimp only
    rw [estimate,estimate,← Rank.Law.mean_sub]
    exact absmean _ _

theorem area_zero (p : Rank.Law Ω) (U : Ω → ℝ) :
    (∫ t : ℝ, min 1 ((2:ℝ)^t) - estimate p U ((2:ℝ)^t)) = p.mean U := by
  simpa only [estimate,psi,neg_zero,rpow_zero,mul_one,Rank.Law.mean_const,sub_zero] using
    (area_aux p U (fun _ => 0)).2

variable {A Y Z : Type} (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z)

def imageY (y : Values W) : Values (f ∘ W) := ⟨f y.val,by
  obtain ⟨u,hu⟩ := y.property
  exact ⟨u,congrArg f hu⟩⟩

def inc (y : Values W) (i : Row X W y) : Row X (f ∘ W) (imageY W f y) :=
  ⟨i.val,by
    obtain ⟨u,hu⟩ := i.property
    exact ⟨⟨u.val,congrArg f u.property⟩,hu⟩⟩

omit [Fintype Ω] in
theorem inc_inj (y : Values W) : Function.Injective (inc X W f y) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Row X (f ∘ W) (imageY W f y) => z.val) h)

def coarse (y : Values W) (i : Row X W y) :=
  post p X (f ∘ W) (imageY W f y) (inc X W f y i)

theorem coarse_pos (y : Values W) (i : Row X W y) :
    0 < coarse p X W f y i := Rank.Law.pos _ _

theorem coarse_sum (y : Values W) : (∑ i, coarse p X W f y i) ≤ 1 := by
  let q := post p X (f ∘ W) (imageY W f y)
  change (∑ i, q (inc X W f y i)) ≤ 1
  rw [← Finset.sum_image (fun _ _ _ _ h => inc_inj X W f y h),← q.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (q.pos i).le)

def truth (y : Values W) (i : Row X W y) :=
  logb 2 (post p X W y i / coarse p X W f y i)

/-- Zero-weight summands outside the fine row have min(0,s*b) = 0. -/
def L (y : Values W) (s : ℝ) :=
  ∑ i, min (post p X W y i) (s * coarse p X W f y i)

theorem L_eq (y : Values W) {s : ℝ} (hs : 0 ≤ s) :
    L p X W f y s = estimate (post p X W y) (truth p X W f y) s := by
  exact Finset.sum_congr rfl fun i _ =>
    (price_identity _ _ _ ((post p X W y).pos i).le (coarse_pos p X W f y i) hs).symm

theorem L_le (y : Values W) {s : ℝ} (hs : 0 ≤ s) :
    L p X W f y s ≤ min 1 s := by
  apply le_min
  · exact (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans_eq (post p X W y).total
  · apply (Finset.sum_le_sum (fun i _ => min_le_right _ _)).trans
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hs (coarse_sum p X W f y)

theorem mean_area :
    (obs p X W).mean (fun y => area (fun s => min 1 s) (L p X W f y)) =
      H p X (f ∘ W) - H p X W := by
  have hy : ∀ y : Values W, area (fun s => min 1 s) (L p X W f y) =
      (post p X W y).mean (truth p X W f y) := by
    intro y
    rw [← area_zero]
    unfold area
    apply integral_congr_ae
    filter_upwards with t
    have hs : (0:ℝ) ≤ 2 ^ (t:ℝ) := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr (L_le p X W f y hs)),L_eq p X W f y hs]
  simp_rw [hy]
  rw [← disintegrate,H,H,← Rank.Law.mean_sub]
  apply congrArg p.mean
  funext u
  change logb 2 (prob p X W u / prob p X (f ∘ W) u) = _
  rw [logb_div (prob_pos _ _ _ _).ne' (prob_pos _ _ _ _).ne']
  ring
end Info.Agg
