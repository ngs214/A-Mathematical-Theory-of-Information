import Information.ScoreLaw
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale.Score
variable {f : ℝ → ℝ} {n N : ℕ}

def reward (N : ℕ) (w : ℕ → ℝ) (i j : Block N) := if i = j then pairWeight w i else 0

theorem hidden_value (A : Chan) (N : ℕ) [NeZero N] (w : ℕ → ℝ) :
    hidden A N w = value A (reward N w) := by
  have he (e : Block N → A.X) (d : A.Y → Block N) :
      gain A (reward N w) e d = ∑ y, pairWeight w (d y) * (A.W (e (d y))).p y := by
    unfold gain avg
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp [reward,mul_ite,mul_comm]
  rw [hidden,dif_pos (NeZero.pos N)]
  apply le_antisymm
  · apply peak_le
    intro e
    choose d hd using fun y : A.Y =>
      at_peak (fun u => pairWeight w u * (A.W (e u)).p y)
    simp_rw [hd]
    rw [← he]
    exact gain_le _ _ _ _
  obtain ⟨e,d,hh⟩ := achieve A (reward N w)
  rw [hh,he]
  exact le_trans (sum_le_sum fun y _ => le_peak (fun u =>
    pairWeight w u * (A.W (e u)).p y) (d y))
    (le_peak (fun g : Block N → A.X => ∑ y,
      peak (fun u => pairWeight w u * (A.W (g u)).p y)) e)

theorem pair_total (N : ℕ) (w : ℕ → ℝ) :
    ∑ i : Block N, pairWeight w i = ∑ i ∈ range N, w i := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [pairWeight,powTwo]
  field_simp

def endZ (n : ℕ) := z n (n^2)
def prior (hf : Shape f) (n : ℕ) [NeZero n] : Law (Block (n^2)) :=
  if hp : 0 < f (endZ n) then
    { p := fun i => pairWeight (weight f n) i / f (endZ n)
      nonneg := fun i => div_nonneg (div_nonneg (weights_nn hf (NeZero.pos n) _) (by positivity)) hp.le
      total := by
        rw [← sum_div,pair_total,weights_sum hf]
        exact div_self hp.ne' }
  else Info.uniform _

def S (A : Chan) (hf : Shape f) (n : ℕ) :=
  if hn : 0 < n then
    letI : NeZero n := ⟨hn.ne'⟩
    value A (fun i j : Block (n^2) => if i = j then (prior hf n).p i else 0)
  else 0

theorem scaled (A : Chan) (hf : Shape f) (hn : 0 < n) :
    f (endZ n)*S A hf n = hidden A (n^2) (weight f n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [S,dif_pos hn,hidden_value]
  have hz := (hf.unit (z_unit n (n^2))).1
  change 0 ≤ f (endZ n) at hz
  unfold value
  rw [← H_scale _ _ _ hz]
  congr 1
  funext i j
  dsimp only [reward]
  split
  · by_cases h : 0 < f (endZ n)
    · rw [prior,dif_pos h]
      dsimp only
      exact mul_div_cancel₀ _ h.ne'
    have he := le_antisymm (le_of_not_gt h) hz
    have hw := single_le_sum (f:=weight f n) (fun k _ => weights_nn hf hn k)
      (mem_range.mpr i.1.isLt)
    rw [weights_sum hf] at hw
    have hz' := le_antisymm (hw.trans he.le) (weights_nn hf hn _)
    rw [he,zero_mul,pairWeight,hz',zero_div]
  rw [mul_zero]

theorem score_transfer (A : Chan) (hf : Shape f) (hn : 0 < n) {b : ℕ} (hb : 0 < b) :
    0 ≤ mean A (fun k => f (X n k)) - f (endZ n)*S A hf n ∧
    mean A (fun k => f (X n k)) - f (endZ n)*S A hf n ≤
      omegaF f ((b:ℝ)/n) + f (endZ n)*(((n^2:ℕ):ℝ)-1)/(2:ℝ)^b := by
  have h := hide_level A (n^2) b (weight f n) (by positivity) hb (fun i _ => weights_nn hf hn i)
  rw [← reveal A hf n 0,← reveal A hf n b,weights_sum hf] at h
  rw [scaled A hf hn]
  refine ⟨sub_nonneg.mpr h.1,?_⟩
  have hs := (has_mean A (g:=fun k => f (X n (k-b))) (fun k => hf.unit (z_unit _ _))).add
    ((law_total A).mul_left (omegaF f ((b:ℝ)/n)))
  have hh := compare (has_mean A (g:=fun k => f (X n k)) (fun k => hf.unit (z_unit _ _))) hs
    (fun k => by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg A k)
      exact sub_le_iff_le_add'.mp (abs_le.mp (omega_le hf (z_unit _ _) (z_unit _ _)
        (z_shift hn k b))).2)
  rw [mul_one] at hh
  unfold endZ
  linarith [h.2]
end Info.Scale.Score
