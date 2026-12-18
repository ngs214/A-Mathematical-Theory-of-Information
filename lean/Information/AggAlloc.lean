import Information.RankBlock
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Rank.Allocation
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable (w : Weights I) {r : ℝ}

def peak := univ.sup' (show (univ : Finset I).Nonempty from ⟨w.live.choose,mem_univ _⟩) w.a

theorem peak_le {t : ℝ} : peak w ≤ t ↔ ∀ i, w.a i ≤ t := by
  simp [peak,Finset.sup'_le_iff]

theorem peak_best (i : I) : w.a i ≤ peak w := (peak_le w).mp le_rfl i

theorem peak_join (u : Weights J) : peak (join w u) = max (peak w) (peak u) := by
  apply le_antisymm
  · apply (peak_le _).mpr
    rintro (i|j)
    · exact (peak_best w i).trans (le_max_left _ _)
    exact (peak_best u j).trans (le_max_right _ _)
  exact max_le ((peak_le _).mpr (fun i => peak_best (join w u) (.inl i)))
    ((peak_le _).mpr (fun j => peak_best (join w u) (.inr j)))

def A (r : ℝ) := if -1 < r then normP w (1/(1+r)) else peak w

theorem A_pos (r : ℝ) : 0 < A w r := by
  rw [A]
  split
  · exact norm_pos _ _
  obtain ⟨i,h⟩ := w.live
  exact h.trans_le (peak_best w i)

theorem optimize (hw : ∀ i, 0 < w.a i) :
    (0 < r → IsGLB (Set.range (bound w r)) (A w r)) ∧
    (r < 0 → IsLUB (Set.range (bound w r)) (A w r)) := by
  constructor
  · intro h
    have h' : -1 < r := by linarith
    rw [A,if_pos h']
    exact ((factor w hw h' h.ne').2.1 h).isGLB
  intro h
  rw [A]
  split
  · next h' => exact ((factor w hw h' h.ne).2.2.1 h).isLUB
  next k =>
    obtain ⟨i,he,l⟩ := low_factor w (le_of_not_gt k)
    rw [le_antisymm ((peak_le w).mpr he) (peak_best w i)]
    exact l

theorem block_optimize (hw : ∀ i, 0 < w.a i) {t : ℝ} (ht : 0 < t) :
    (0 < r → IsGLB (Set.range (block w r t)) (t^(-r) * A w r)) ∧
    (r < 0 → IsLUB (Set.range (block w r t)) (t^(-r) * A w r)) := by
  have hp := rpow_pos_of_pos ht (-r)
  constructor
  · intro hr
    obtain ⟨l,h⟩ := (optimize w hw).1 hr
    constructor
    · rintro _ ⟨q,rfl⟩
      rw [block_scale w _ ht]
      exact mul_le_mul_of_nonneg_left (l ⟨q,rfl⟩) hp.le
    intro b hb
    rw [← div_le_iff₀' hp]
    apply h
    rintro _ ⟨q,rfl⟩
    rw [div_le_iff₀' hp,← block_scale w _ ht]
    exact hb ⟨q,rfl⟩
  intro hr
  obtain ⟨l,h⟩ := (optimize w hw).2 hr
  constructor
  · rintro _ ⟨q,rfl⟩
    rw [block_scale w _ ht]
    exact mul_le_mul_of_nonneg_left (l ⟨q,rfl⟩) hp.le
  intro b hb
  rw [← le_div_iff₀' hp]
  apply h
  rintro _ ⟨q,rfl⟩
  rw [le_div_iff₀' hp,← block_scale w _ ht]
  exact hb ⟨q,rfl⟩

theorem A_single {t : ℝ} (ht : 0 < t) (r : ℝ) : A (unit t ht) r = t := by
  rw [A]
  split
  · next h =>
      have h1 : 0 < 1+r := by linarith
      exact scale (one_div_ne_zero h1.ne') ht
  exact le_antisymm ((peak_le _).mpr fun _ => le_rfl) (peak_best (unit t ht) ())

theorem A_replace (u : Weights J) (r : ℝ) :
    A (join w u) r = A (join (unit (A w r) (A_pos w r)) u) r := by
  have e := A_single (A_pos w r) r
  by_cases h : -1 < r
  · have h1 : 0 < 1+r := by linarith
    simp only [A,if_pos h]
    exact substitute w u (by positivity)
  simp only [A,if_neg h,peak_join] at e ⊢
  rw [e]

theorem A_order (b : Weights B) (u : Weights J) (r : ℝ) (h : A w r ≤ A b r) :
    A (join w u) r ≤ A (join b u) r := by
  by_cases he : -1 < r
  · have h1 : 0 < 1+r := by linarith
    simp only [A,if_pos he] at h ⊢
    exact (order w b u (by positivity)).mpr h
  simp only [A,if_neg he,peak_join] at h ⊢
  exact max_le_max h le_rfl

end Info.Rank.Allocation
