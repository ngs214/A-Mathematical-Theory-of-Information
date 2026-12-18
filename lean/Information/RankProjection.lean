import Information.RankExperiment

/-! A finite support can be separated from each given point by a projection.
    Taking a centered finite difference then recovers an individual atom exactly. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

lemma small_pos (S : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, 0 < x → δ < x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    by_cases h' : 0 < a
    · refine ⟨min δ (a/2), by positivity, fun x hx hx' => ?_⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (h x hx hx')
    · exact ⟨δ,hδ,by intro x hx hx'; rcases mem_insert.mp hx with rfl|hx; contradiction; exact h x hx hx'⟩

def proj (v w : X → ℝ) := ∑ i, v i * w i

def bump (v : X → ℝ) (i : X) (t : ℝ) : X → ℝ := fun j => v j + if j = i then t else 0

lemma proj_bump (v w : X → ℝ) (i : X) (t : ℝ) :
    proj (bump v i t) w = proj v w + t * w i := by
  simp [proj, bump, add_mul, ite_mul, sum_add_distrib]

lemma separate_at (S : Finset (X → ℝ)) (u : X → ℝ) :
    ∃ v : X → ℝ, ∀ w ∈ S, w ≠ u → proj v w ≠ proj v u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases h : a = u ∨ proj v a ≠ proj v u
    · refine ⟨v,fun w hw hne => ?_⟩
      rcases mem_insert.mp hw with rfl|h'
      · exact h.resolve_left hne
      · exact hv w h' hne
    push_neg at h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h.1
    let bad := fun w : X → ℝ => (proj v u - proj v w) / (w i - u i)
    obtain ⟨t,ht,ht'⟩ := small_pos (S.image bad)
    refine ⟨bump v i t,fun w hw hwu he => ?_⟩
    rw [proj_bump, proj_bump] at he
    rcases mem_insert.mp hw with rfl|hw
    · exact mul_ne_zero ht.ne' (sub_ne_zero.mpr hi) (by linarith [h.2])
    by_cases hwi : w i = u i
    · rw [hwi] at he
      exact hv w hw hwu (by linarith)
    have et : t = bad w := (eq_div_iff (sub_ne_zero.mpr hwi)).mpr (by linarith)
    exact (ht' t (et.symm ▸ mem_image_of_mem bad hw) ht).false

def projValue (p : Law X) (K : Channel X Y) (v : X → ℝ) (t : ℝ) :=
  value p K fun w => |proj v w - t|

lemma hat (u δ : ℝ) (hδ : 0 < δ) (h : δ ≤ |u|) : |u+δ| + |u-δ| - 2*|u| = 0 := by
  rcases le_total u 0 with h'|h'
  · rw [abs_of_nonpos h'] at h
    rw [abs_of_nonpos (by linarith : u+δ ≤ 0), abs_of_nonpos (by linarith : u-δ ≤ 0),
      abs_of_nonpos h']
    ring
  · rw [abs_of_nonneg h'] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ u+δ), abs_of_nonneg (by linarith : 0 ≤ u-δ),
      abs_of_nonneg h']
    ring

lemma atom_hat (p : Law X) (K : Channel X Y) (v u : X → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ y, posterior p.mass K y ≠ u → δ ≤ |proj v (posterior p.mass K y) - proj v u|) :
    projValue p K v (proj v u-δ) + projValue p K v (proj v u+δ) -
      2 * projValue p K v (proj v u) = 2*δ * posteriorLaw p K u := by
  simp only [projValue, value, posteriorLaw, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : posterior p.mass K y = u
  · simp [he, abs_of_pos hδ]
    ring
  simp only [if_neg he, mul_zero]
  have hi := hat _ _ hδ (h y he)
  rw [show proj v (posterior p.mass K y) - (proj v u - δ) =
      proj v (posterior p.mass K y) - proj v u + δ by ring, ← sub_sub]
  have eq := congrArg (fun z => mass p.mass K y * z) hi
  dsimp only at eq
  linarith

theorem projected_recovery (p : Law X) (K : Channel X Y) (W : Channel X Z)
    (he : ∀ v t, projValue p K v t = projValue p W v t) :
    posteriorLaw p K = posteriorLaw p W := by
  funext u
  let S := univ.image (posterior p.mass K) ∪ univ.image (posterior p.mass W)
  obtain ⟨v,hv⟩ := separate_at S u
  obtain ⟨δ,hδ,hsmall⟩ := small_pos (S.image (fun w => |proj v w - proj v u|))
  have h (w : X → ℝ) (hw : w ∈ S) (hne : w ≠ u) : δ ≤ |proj v w - proj v u| :=
    (hsmall _ (mem_image_of_mem _ hw) (abs_pos.mpr (sub_ne_zero.mpr (hv w hw hne)))).le
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) hδ).ne'
  rw [← atom_hat p K v u δ hδ (fun y => h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ y)))),
    ← atom_hat p W v u δ hδ (fun z => h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ z)))),
    he, he, he]

end Info.Rank
