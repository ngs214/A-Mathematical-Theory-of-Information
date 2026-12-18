import Information.RankHide
import Information.Concentration
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Score
def z (n k : ℕ) := (k:ℝ)/(n+(k:ℝ))
def X (n k : ℕ) := z n (min k (n^2))
def a (R : ℝ) := R/(1+R)
def mean (A : Chan) (g : ℕ → ℝ) := ∑' i, g i * mass A i
def weight (f : ℝ → ℝ) (n i : ℕ) := f (z n (i+1)) - f (z n i)
structure Shape (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  mono : MonotoneOn f (Set.Icc 0 1)
  cont : ContinuousOn f (Set.Icc 0 1)

variable {f : ℝ → ℝ} {n b : ℕ}
theorem Shape.unit (hf : Shape f) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    f x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hf.zero.ge.trans (hf.mono ⟨le_rfl,zero_le_one⟩ hx hx.1),
   (hf.mono hx ⟨zero_le_one,le_rfl⟩ hx.2).trans hf.one.le⟩
theorem z_unit (n k : ℕ) : z n k ∈ Set.Icc (0:ℝ) 1 := by
  unfold z
  exact ⟨by positivity,div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) (by positivity)⟩
theorem z_lt (hn : 0 < n) (k : ℕ) : z n k < 1 := by
  exact (div_lt_one (by positivity : 0 < (n:ℝ)+k)).mpr (by simp [hn])
theorem z_pos (n k : ℕ) (hk : 0 < k) : 0 < z n k := by unfold z;positivity
theorem z_mono (hn : 0 < n) : StrictMono (z n) := by
  intro i j h
  unfold z
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr h) (Nat.cast_pos (α:=ℝ) |>.mpr hn)]

theorem z_shift (hn : 0 < n) (k b : ℕ) :
    |X n k-X n (k-b)| ≤ (b:ℝ)/n := by
  let u := min k (n^2)
  let v := min (k-b) (n^2)
  have h : v ≤ u := by unfold v u; omega
  have hu : (u:ℝ) ≤ (v:ℝ)+b := by exact_mod_cast (show u ≤ v+b by unfold u v; omega)
  change |z n u - z n v| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((z_mono hn).monotone h))]
  change z n u - z n v ≤ _
  have hv : (v:ℝ)/(n+(u:ℝ)) ≤ z n v :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hh : z n u - (v:ℝ)/(n+(u:ℝ)) ≤ (b:ℝ)/n := by
    unfold z
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hu) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by simp))
  linarith

theorem weights_nn (hf : Shape f) (hn : 0 < n) (i : ℕ) : 0 ≤ weight f n i :=
  sub_nonneg.mpr (hf.mono (z_unit _ _) (z_unit _ _) ((z_mono hn) (Nat.lt_succ_self _)).le)
theorem weights_sum (hf : Shape f) (n k : ℕ) :
    ∑ i ∈ range k, weight f n i = f (z n k) := by
  unfold weight
  rw [sum_range_sub (fun i => f (z n i))]
  simp [z,hf.zero]

theorem has_mean (A : Chan) {g : ℕ → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun i => g i * mass A i) (mean A g) := by
  exact (Summable.of_nonneg_of_le (fun i => mul_nonneg (hg i).1 (mass_nonneg _ _))
    (fun i => mul_le_of_le_one_left (mass_nonneg _ _) (hg i).2) (law_total A).summable).hasSum

theorem compare {g h : ℕ → ℝ} {u v : ℝ} (hg : HasSum g u) (hh : HasSum h v)
    (le : ∀ i, g i ≤ h i) : u ≤ v :=
  hg.tsum_eq ▸ hh.tsum_eq ▸ hg.summable.tsum_le_tsum le hh.summable

theorem reveal (A : Chan) (hf : Shape f) (n b : ℕ) :
    mean A (fun k => f (X n (k-b))) =
    ∑ i ∈ range (n^2), weight f n i * survival A (i+1+b) := by
  apply HasSum.tsum_eq
  have hs := hasSum_sum (s:=range (n^2)) (fun i _ =>
    (has_tail A (i+1+b)).mul_left (weight f n i))
  apply hs.congr_fun
  intro k
  simp only [mul_ite,mul_zero,← sum_filter]
  have he : (range (n^2)).filter (fun i => i+1+b ≤ k) = range (min (k-b) (n^2)) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [he,← sum_mul,weights_sum hf]
  rfl

def omegaF (f : ℝ → ℝ) (h : ℝ) :=
  sSup {v : ℝ | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
    |x-y| ≤ h ∧ v = |f x - f y|}
theorem omega_le (hf : Shape f) {x y h : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (he : |x-y| ≤ h) : |f x-f y| ≤ omegaF f h := by
  unfold omegaF
  refine le_csSup ?_ ⟨x,hx,y,hy,he,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨u,hu,v,hv,_,rfl⟩
  exact abs_le.mpr ⟨by linarith [(hf.unit hu).1,(hf.unit hv).2],
    by linarith [(hf.unit hu).2,(hf.unit hv).1]⟩
end Info.Scale.Score
