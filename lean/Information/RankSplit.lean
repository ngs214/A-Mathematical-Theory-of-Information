import Information.RankCenter

/-! Utility gains from a binary column split. A two-action payoff realizes
    the absolute-value witness from the appendix. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U]

def piece (i : X) (ε : ℝ) (x : X → ℝ) (s : Bool) (k : X) :=
  (x k + if k = i then (if s then ε else -ε) * x k else 0) / 2

omit [Fintype X] in
lemma piece_nn (i : X) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (x : X → ℝ) (hx : ∀ k, 0 ≤ x k) (s : Bool) (k : X) : 0 ≤ piece i ε x s k := by
  have := hx k
  unfold piece
  split
  · split <;> nlinarith
  · positivity

omit [Fintype X] in
lemma pieces (i : X) (ε : ℝ) (x : X → ℝ) (k : X) :
    piece i ε x true k + piece i ε x false k = x k := by
  by_cases h : k = i <;> simp [piece,h]
  ring

def bonus (i : X) (ε : ℝ) (F : X → U → ℝ) (x : X → ℝ) :=
  (∑ s, scoreCol F (piece i ε x s)) - scoreCol F x

lemma bonus_nn (i : X) (ε : ℝ) (F : X → U → ℝ) (x : X → ℝ) :
    0 ≤ bonus i ε F x := by
  rw [bonus,sub_nonneg,Fintype.sum_bool]
  apply peak_le
  intro u
  apply le_trans _ (add_le_add (le_peak _ u) (le_peak _ u))
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => by rw [← mul_add,pieces]

lemma bonus_mul (i : X) (ε : ℝ) (F : X → U → ℝ) (x v : X → ℝ) :
    bonus i ε (reweight F v) x = bonus i ε F (fun k => v k * x k) := by
  have he (w : X → ℝ) :
      scoreCol (reweight F v) w = scoreCol F (fun k => v k * w k) := by
    simp only [reweight,scoreCol,mul_assoc]
  have hp (s : Bool) :
      (fun k => v k * piece i ε x s k) = piece i ε (fun k => v k * x k) s := by
    funext k
    cases s <;> by_cases h : k = i <;> simp [piece,h] <;> ring
  simp only [bonus,he,hp]

lemma score_mul (F : X → U → ℝ) (x : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    scoreCol F (fun k => c * x k) = c * scoreCol F x := by
  simp only [scoreCol,mul_left_comm _ c,← mul_sum]
  apply le_antisymm
  · exact peak_le _ fun u => mul_le_mul_of_nonneg_left (le_peak (fun u => ∑ k, F k u * x k) u) hc
  · obtain ⟨u,hu⟩ := at_peak (fun u => ∑ k, F k u * x k)
    rw [hu]
    exact le_peak (fun u => c * (∑ k, F k u * x k)) u

lemma bonus_zero (i : X) (F : X → U → ℝ) (x : X → ℝ) : bonus i 0 F x = 0 := by
  have hp (s : Bool) : piece i 0 x s = fun k => (1/2 : ℝ) * x k := by
    funext k
    simp [piece]
    ring
  simp only [bonus,Fintype.sum_bool,hp,score_mul F x (show (0:ℝ) ≤ 1/2 by norm_num)]
  ring

def absTest (u : X → ℝ) (k : X) (s : Bool) := if s then u k else -u k

lemma abs_score (u x : X → ℝ) : scoreCol (absTest u) x = |proj u x| := by
  have ht (s : Bool) : (∑ k, absTest u k s * x k) = if s then proj u x else -proj u x := by
    cases s <;> simp [absTest,proj,sum_neg_distrib]
  simp only [scoreCol,ht]
  apply le_antisymm
  · apply peak_le
    intro s
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  · rw [abs_eq_max_neg]
    let g (s : Bool) := if s then proj u x else -proj u x
    exact max_le (le_peak g true) (le_peak g false)

lemma proj_piece (i : X) (ε : ℝ) (u x : X → ℝ) (s : Bool) :
    proj u (piece i ε x s) =
    (proj u x + (if s then ε else -ε) * (u i * x i)) / 2 := by
  simp only [piece,proj,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib,mul_ite,mul_zero]
  simp only [sum_ite_eq',mem_univ,if_true]
  ring

lemma abs_bonus (i : X) (ε : ℝ) (u x : X → ℝ) :
    bonus i ε (absTest u) x = (|proj u x + ε * (u i * x i)| +
      |proj u x - ε * (u i * x i)| - 2 * |proj u x|) / 2 := by
  simp [bonus,Fintype.sum_bool,abs_score,proj_piece,abs_div,sub_eq_add_neg]
  ring

lemma abs_bonus_zero (i : X) (ε : ℝ) (u x : X → ℝ)
    (h : |ε * (u i * x i)| ≤ |proj u x|) : bonus i ε (absTest u) x = 0 := by
  rw [abs_bonus]
  rcases le_total (proj u x) 0 with hx|hx
  · rw [abs_of_nonpos hx] at h
    have hh := abs_le.mp h
    rw [abs_of_nonpos (by linarith : proj u x + ε * (u i * x i) ≤ 0),
      abs_of_nonpos (by linarith : proj u x - ε * (u i * x i) ≤ 0),abs_of_nonpos hx]
    ring
  · rw [abs_of_nonneg hx] at h
    have hh := abs_le.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ proj u x + ε * (u i * x i)),
      abs_of_nonneg (by linarith : 0 ≤ proj u x - ε * (u i * x i)),abs_of_nonneg hx]
    ring

end Info.Rank
