import Information.Continuation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Shortfall

/-- At the join, the difference quotient is exactly the positive part. -/
theorem square_deriv (x : ℝ) : HasDerivAt (fun u : ℝ => (max u 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    simp only [max_eq_right (le_of_lt hu),ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  · subst x
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hc : Continuous (fun u : ℝ => max u 0) := continuous_id.max continuous_const
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    rw [max_self,mul_zero]
    simp only [max_self] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≠ 0 at hu
    simp only [zero_add,max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
      smul_eq_mul]
    rcases le_total u 0 with e|e
    · rw [max_eq_right e]; ring
    rw [max_eq_left e]
    field_simp
    ring
  rw [max_eq_left h.le]
  have ht : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  apply ht.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with u hu
  exact congrArg (fun u : ℝ => u^2) (max_eq_left (le_of_lt hu))

variable {J : Type} [Fintype J]

def residual (w q : J → ℝ) (j : J) := max (w j - q j) 0
def cost (w q : J → ℝ) := ∑ j, residual w q j ^ 2
def pairing (p q : J → ℝ) := ∑ j, p j * q j
def path (q y : J → ℝ) (u : ℝ) := q + u • (y-q)

theorem path_deriv (w q y : J → ℝ) :
    HasDerivAt (fun u : ℝ => cost w (path q y u)) (-2 * pairing (residual w q) (y-q)) 0 := by
  have h (j : J) : HasDerivAt (fun u : ℝ => residual w (path q y u) j ^ 2)
      (-2 * (residual w q j * (y-q) j)) 0 := by
    let f := fun u : ℝ => w j - (q j + u * (y-q) j)
    have hf : HasDerivAt f (-(y-q) j) 0 := by
      simpa only [one_mul] using
        ((((hasDerivAt_id' (0:ℝ)).mul_const ((y-q) j)).const_add (q j)).const_sub (w j))
    have hd := (square_deriv (f 0)).comp 0 hf
    have he : 2 * max (f 0) 0 * (-(y-q) j) = -2 * (residual w q j * (y-q) j) := by
      simp only [f,residual,zero_mul,add_zero]
      ring
    rw [he] at hd
    exact hd
  rw [pairing,mul_sum]
  exact HasDerivAt.sum (A:=fun j u => residual w (path q y u) j ^ 2) (fun j _ => h j)

omit [Fintype J] in
theorem path_mem {K : Set (J → ℝ)} (hc : Convex ℝ K) {q y : J → ℝ} (hq : q ∈ K) (hy : y ∈ K)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : path q y u ∈ K := by
  have he : path q y u = (1-u) • q + u • y := by
    funext j
    simp only [path,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [he]
  exact hc hq hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)

theorem derivative_nonnegative {K : Set (J → ℝ)} (hc : Convex ℝ K)
    {w q y : J → ℝ} (hq : q ∈ K) (hm : IsMinOn (cost w) K q) (hy : y ∈ K) :
    0 ≤ -2 * pairing (residual w q) (y-q) := by
  apply ge_of_tendsto (path_deriv w q y).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with u hu hu'
  change 0 < u at hu
  change u < 1 at hu'
  rw [zero_add,smul_eq_mul,show path q y 0 = q by simp [path]]
  exact mul_nonneg (inv_nonneg.mpr hu.le) (sub_nonneg.mpr
    (hm (path_mem hc hq hy ⟨hu.le,hu'.le⟩)))

theorem cost_min {K : Set (J → ℝ)} (hn : K.Nonempty) (hc : IsCompact K) (w : J → ℝ) :
    ∃ q ∈ K, IsMinOn (cost w) K q := by
  have h : Continuous (cost w) :=
    continuous_finset_sum _ fun j _ => ((continuous_const.sub (continuous_apply j)).max
      continuous_const).pow _
  exact hc.exists_isMinOn hn h.continuousOn

omit [Fintype J] in
theorem residual_zero {w q : J → ℝ} : residual w q = 0 ↔ w ≤ q := by
  constructor
  · intro h j
    have e := congrFun h j
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq e)
  intro h
  exact funext fun j => max_eq_right (sub_nonpos.mpr (h j))

theorem residual_positive {w q : J → ℝ} (h : residual w q ≠ 0) :
    0 < ∑ j, residual w q j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun j _ => le_max_right _ _) ⟨i,mem_univ _,(le_max_right _ _).lt_of_ne hi.symm⟩

def normalized (w q : J → ℝ) (h : residual w q ≠ 0) : Law J :=
  ⟨fun j => residual w q j / ∑ i, residual w q i,
   fun _ => div_nonneg (le_max_right _ _) (residual_positive h).le,
   by rw [← sum_div,div_self (residual_positive h).ne']⟩

theorem pairing_sub (p q y : J → ℝ) : pairing p (y-q) = pairing p y - pairing p q := by
  simp only [pairing,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem supporting {K : Set (J → ℝ)} (hc : Convex ℝ K) {w q : J → ℝ}
    (hq : q ∈ K) (hm : IsMinOn (cost w) K q) :
    IsGreatest (pairing (residual w q) '' K) (pairing (residual w q) q) := by
  refine ⟨Set.mem_image_of_mem _ hq,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have h := derivative_nonnegative hc hq hm hy
  rw [pairing_sub] at h
  linarith

theorem normalized_pairing {w q : J → ℝ} (h : residual w q ≠ 0) (x : J → ℝ) :
    pairing (normalized w q h).p x = pairing (residual w q) x / ∑ j, residual w q j := by
  simp only [normalized,pairing,div_mul_eq_mul_div,← sum_div]

theorem normalized_supporting {K : Set (J → ℝ)} (hc : Convex ℝ K) {w q : J → ℝ}
    (hq : q ∈ K) (hm : IsMinOn (cost w) K q) (h : residual w q ≠ 0) :
    IsGreatest (pairing (normalized w q h).p '' K) (pairing (normalized w q h).p q) := by
  refine ⟨Set.mem_image_of_mem _ hq,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [normalized_pairing,normalized_pairing]
  exact div_le_div_of_nonneg_right ((supporting hc hq hm).2
    (Set.mem_image_of_mem _ hy)) (residual_positive h).le

theorem residual_gap {w q : J → ℝ} (h : residual w q ≠ 0) :
    pairing (residual w q) (w-q) = cost w q ∧ 0 < cost w q := by
  constructor
  · apply sum_congr rfl
    intro j _
    rw [Pi.sub_apply,residual]
    rcases le_total (w j - q j) 0 with e|e
    · rw [max_eq_right e]; ring
    rw [max_eq_left e,pow_two]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem normalized_gap {w q : J → ℝ} (h : residual w q ≠ 0) :
    pairing (normalized w q h).p (w-q) =
      (∑ j, residual w q j ^ 2) / (∑ j, residual w q j) ∧
    0 < pairing (normalized w q h).p (w-q) := by
  rw [normalized_pairing,(residual_gap h).1]
  exact ⟨rfl,div_pos (residual_gap h).2 (residual_positive h)⟩

end Info.Scale.Shortfall
