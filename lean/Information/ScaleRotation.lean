import Information.ScaleQuantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Continuous shift on [0,1), exact interval lengths and deterministic
    spacing of the rotated grid for each shift. -/
noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace Info.Scale.Shift

abbrev unitI := Set.Ico (0:ℝ) 1
def rotate (t u : ℝ) := if u+t < 1 then u+t else u+t-1
def strip (t a b : ℝ) := {u | u ∈ unitI ∧ rotate t u ∈ Set.Ico a b}

theorem rotate_mem {t u : ℝ} (ht : t ∈ unitI) (hu : u ∈ unitI) : rotate t u ∈ unitI := by
  rw [Set.mem_Ico]
  rcases ht with ⟨ht,ht'⟩
  rcases hu with ⟨hu,hu'⟩
  unfold rotate
  split <;> constructor <;> linarith

theorem rotate_fract {t u : ℝ} (ht : t ∈ unitI) (hu : u ∈ unitI) :
    rotate t u = Int.fract (u+t) := by
  have h := Int.fract_eq_self.mpr (rotate_mem ht hu)
  refine h.symm.trans ?_
  unfold rotate
  split
  · rfl
  · exact Int.fract_sub_one _

theorem strip_formula {a b t : ℝ} (ht : t ∈ unitI) (ha : 0 ≤ a) (hb : b ≤ 1) :
    strip t a b = Set.Ico (max a t - t) (max b t - t) ∪
      Set.Ico (min a t + 1 - t) (min b t + 1 - t) := by
  rcases ht with ⟨ht,ht'⟩
  ext u
  simp only [strip,unitI,rotate,Set.mem_setOf_eq,Set.mem_Ico,Set.mem_union,
    sub_le_iff_le_add,lt_sub_iff_add_lt,max_le_iff,lt_max_iff,
    min_add, min_le_iff,lt_min_iff]
  split
  · next h =>
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      left
      exact ⟨⟨h3,by linarith⟩,Or.inl h4⟩
    · rintro (⟨⟨h1,h2⟩,h3|h3⟩|⟨h1,h2⟩)
      · exact ⟨⟨by linarith,by linarith⟩,h1,h3⟩
      · linarith
      · rcases h1 with h1|h1 <;> linarith
  · next h =>
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      right
      exact ⟨Or.inl (by linarith),by linarith,by linarith⟩
    · rintro (⟨⟨h1,h2⟩,h3|h3⟩|⟨h1,h2,h3⟩)
      · linarith
      · linarith
      · rcases h1 with h1|h1
        · exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
        · linarith

theorem strip_volume {a b t : ℝ} (ht : t ∈ unitI) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume (strip t a b) = ENNReal.ofReal (b-a) := by
  rw [strip_formula ht ha hb,measure_union _ measurableSet_Ico,volume_Ico,volume_Ico,
    ← ENNReal.ofReal_add (by linarith [max_le_max_right t hab])
      (by linarith [min_le_min_right t hab])]
  · congr 1
    linarith [min_add_max a t,min_add_max b t]
  · apply Set.disjoint_left.mpr
    rintro u ⟨_,h1⟩ ⟨h2,_⟩
    linarith [max_le hb ht.2.le,le_min ha ht.1]

variable {n : ℕ+}

def shift (i : Fin n) := (i.val:ℝ)/n.val
def sample (u : ℝ) (i : Fin n) := rotate (shift i) u

theorem shift_mem (i : Fin n) : shift i ∈ unitI :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_lt_one (Nat.cast_pos.mpr n.pos)).mpr (Nat.cast_lt.mpr i.isLt)⟩

theorem sample_grid (u : ℝ) (i : Fin n) :
    (n.val:ℝ)*sample u i = n.val*u + i.val ∨
    (n.val:ℝ)*sample u i = n.val*u + i.val - n.val := by
  unfold sample rotate shift
  split
  · left
    rw [mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr n.pos).ne']
  · right
    rw [mul_sub,mul_one,mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr n.pos).ne']

theorem distinct_bins (u a : ℝ) {i j : Fin n} (hi : a ≤ sample u i) (hj : a ≤ sample u j)
    (he : ⌊(n.val:ℝ)*(sample u i - a)⌋₊ = ⌊(n.val:ℝ)*(sample u j - a)⌋₊) : i = j := by
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.val) (sub_nonneg.mpr hi))
  have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n.val) (sub_nonneg.mpr hj))
  have h3 := Nat.lt_floor_add_one ((n.val:ℝ)*(sample u i - a))
  have h4 := Nat.lt_floor_add_one ((n.val:ℝ)*(sample u j - a))
  rw [he] at h1 h3
  have hi' : (i.val:ℝ)+1 ≤ n.val := by exact_mod_cast i.isLt
  have hj' : (j.val:ℝ)+1 ≤ n.val := by exact_mod_cast j.isLt
  have h0 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  have h0' : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  apply Fin.ext
  by_contra hne
  have hl : (i.val:ℝ)+1 ≤ j.val ∨ (j.val:ℝ)+1 ≤ i.val := by
    exact_mod_cast (show i.val+1 ≤ j.val ∨ j.val+1 ≤ i.val by omega)
  rcases sample_grid u i with he|he <;> rcases sample_grid u j with hf|hf <;>
    rcases hl with h|h <;> linarith

theorem grid_count (n : ℕ+) {u : ℝ} (hu : u ∈ unitI) (a : ℝ) :
    (univ.filter (fun i : Fin n => a ≤ sample u i)).card ≤ ⌈(n.val:ℝ)*(1-a)⌉₊ := by
  let S := univ.filter (fun i : Fin n => a ≤ sample u i)
  have hi (i : ↥S) : a ≤ sample u i.val := (mem_filter.mp i.property).2
  let g : ↥S → Fin ⌈(n.val:ℝ)*(1-a)⌉₊ := fun i =>
    ⟨⌊(n.val:ℝ)*(sample u i.val-a)⌋₊,
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hi i)))).mpr
      ((mul_lt_mul_of_pos_left (sub_lt_sub_right (rotate_mem (shift_mem i.val) hu).2 a)
        (Nat.cast_pos.mpr n.pos)).trans_le (Nat.le_ceil _))⟩
  have hg : Function.Injective g := fun i j h =>
    Subtype.ext (distinct_bins u a (hi i) (hi j) (congrArg Fin.val h))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g hg

end Info.Scale.Shift
