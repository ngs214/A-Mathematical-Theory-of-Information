import Information.ScaleSupp
import Information.Unrestricted
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale

abbrev SeriesChan := ℕ → Chan
def err (A B : Chan) := loss 1 A.W B.W
def powTwo (k : ℕ) : ℕ+ := ⟨2^k,by positivity⟩
def ref (R : ℝ) : SeriesChan := fun n => J (powTwo ⌊n*R⌋₊)
def sublinear (d : ℕ → ℕ+) :=
  Tendsto (fun n => bits (d n).val / n) atTop (𝓝 0)
def First (A B : SeriesChan) :=
  ∃ d : ℕ → ℕ+, sublinear d ∧ Tendsto (fun n => err (tag (A n) (d n)) (B n)) atTop (𝓝 0)
def FirstEquiv (A B : SeriesChan) := First A B ∧ First B A
def reversibleAt (A : SeriesChan) (R : ℝ) := 0 ≤ R ∧ FirstEquiv A (ref R)
def reversibleClass (C : Set SeriesChan) := ∀ A ∈ C, ∃ R : ℝ, reversibleAt A R

theorem powTwo_bits (n : ℕ) : bits (powTwo n).val = n := by
  change Real.logb 2 ((2^n : ℕ) : ℝ) = _
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow]
  rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one]

theorem allow {h : ℕ → ℕ} (hs : Tendsto (fun n => (h n : ℝ)/n) atTop (𝓝 0)) :
    sublinear (fun n => powTwo (h n)) := by simpa [sublinear,powTwo_bits] using hs

theorem ref_one (n : ℕ) : ref 1 n = J (powTwo n) := by simp [ref]

theorem err_zero (A B : Chan) : err A B = 0 ↔ B ≤ A := loss_zero A.W B.W
theorem err_nn (A B : Chan) : 0 ≤ err A B := loss_nonneg _ _ _

theorem err_anti {A B : Chan} (h : A ≤ B) (C : Chan) : err B C ≤ err A C := by
  obtain ⟨P,hp,he⟩ := (loss_game 1 A.W C.W).1
  exact ((loss_game 1 B.W C.W).2.1 P (sim_trans h hp)).trans_eq he

theorem triangle (A B C : Chan) : err A C ≤ err B C + err A B := by
  obtain ⟨D,hD⟩ := (unrestricted A.W C.W).2.2.1
  have h₁ := (unrestricted B.W C.W).2.1 C.X C.Y |>.1 D
  have h₂ := (unrestricted A.W B.W).2.1 C.X C.Y |>.1 D
  unfold err
  linarith

theorem perfect {A B : SeriesChan} (h : ℕ → ℕ)
    (hs : Tendsto (fun n => (h n : ℝ)/n) atTop (𝓝 0))
    (he : ∀ n, B n ≤ tag (A n) (powTwo (h n))) : First A B := by
  refine ⟨_,allow hs,?_⟩
  simp only [fun n => (err_zero _ _).mpr (he n)]
  exact
    (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds)

theorem first_refl (A : SeriesChan) : First A A := by
  apply perfect (fun _ => 0) (by simpa using
    (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds))
  exact fun n => (one_tag (A n)).2

theorem tag_capacity (A : Chan) (d m : ℕ+) (h : m.val ≤ d.val * (a A).val) :
    J m ≤ tag A d := by
  apply (lower_iff _ _).mpr
  change m.val ≤ (a (tag A d)).val
  rwa [a_tag]

theorem label_capacity (l d m : ℕ+) (h : m.val ≤ d.val * l.val) :
    J m ≤ tag (J l) d := tag_capacity _ _ _ (by rwa [a_ref])
end Info.Scale
