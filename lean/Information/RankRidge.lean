import Information.RankSmooth

/-! A finite weighted sum of projection tests separates any finite
    posterior support on any nonempty open set of admissible marks. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology ContDiff
variable {X : Type} [Fintype X]

def openMarks (O : Set (X → ℝ)) :=
  IsOpen O ∧ O.Nonempty ∧ ∀ a ∈ O, ∀ i, 0 < a i ∧ a i < 1
def simplex (w : X → ℝ) := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

lemma proj_in {a w : X → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) (hw : simplex w) :
    proj a w ∈ Set.Ioo (0:ℝ) 1 := by
  have he : ∃ i, 0 < w i := by
    by_contra! h
    have h0 := sum_eq_zero (s:=univ) (f:=w) (fun i _ => le_antisymm (h i) (hw.1 i))
    linarith [hw.2]
  obtain ⟨i,hi⟩ := he
  refine ⟨sum_pos' (fun j _ => mul_nonneg (ha j).1.le (hw.1 j))
    ⟨i,mem_univ _,mul_pos (ha i).1 hi⟩, ?_⟩
  rw [← hw.2]
  exact sum_lt_sum (fun j _ => mul_le_of_le_one_left (hw.1 j) (ha j).2.le)
    ⟨i,mem_univ _,mul_lt_of_lt_one_left hi (ha i).2⟩

def shift (a v : X → ℝ) (t : ℝ) := fun i => a i + t*v i
lemma proj_shift (a v w : X → ℝ) (t : ℝ) :
    proj (shift a v t) w = proj a w + t * proj v w := by
  simp [proj, shift, add_mul, mul_assoc, sum_add_distrib, mul_sum]

omit [Fintype X] in
lemma shift_open {O : Set (X → ℝ)} (ho : IsOpen O) {a : X → ℝ} (ha : a ∈ O) (v : X → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), shift a v t ∈ O := by
  have h : Continuous (shift a v) := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  exact h.continuousAt.preimage_mem_nhds (ho.mem_nhds (by rw [show shift a v 0 = a by funext i; simp [shift]]; exact ha))

lemma proj_deriv {f : ℝ → ℝ} (hf : SmoothNP f) (a v w : X → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hw : simplex w) (c : ℝ) :
    HasDerivAt (fun t => c * f (proj (shift a v t) w))
      (c * proj v w * deriv f (proj a w)) 0 := by
  have h : HasDerivAt (fun t => proj (shift a v t) w) (proj v w) (0:ℝ) := by
    simp_rw [proj_shift]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (proj v w)).const_add (proj a w))
  have g : proj (shift a v 0) w ∈ Set.Ioo (0:ℝ) 1 := by
    simpa [proj_shift] using proj_in ha hw
  have e := ((hf.diff _ g).hasDerivAt.comp 0 h).const_mul c
  simpa [Function.comp_def, proj_shift, mul_comm, mul_left_comm, mul_assoc] using e

lemma vanish_deriv {f : ℝ → ℝ} (hf : SmoothNP f) {O : Set (X → ℝ)} (ho : openMarks O)
    (S : Finset (X → ℝ)) (hs : ∀ w ∈ S, simplex w) (c : (X → ℝ) → ℝ) (v : X → ℝ)
    (h : ∀ a ∈ O, ∑ w ∈ S, c w * f (proj a w) = 0) :
    ∀ a ∈ O, ∑ w ∈ S, c w * proj v w * deriv f (proj a w) = 0 := by
  intro a ha
  have hh := HasDerivAt.sum (u:=S) (fun w hw => proj_deriv hf a v w (ho.2.2 a ha) (hs w hw) (c w))
  have he : (fun t => ∑ w ∈ S, c w * f (proj (shift a v t) w)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [shift_open ho.1 ha v] with t ht
    exact h _ ht
  exact hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

lemma ridge_zero {f : ℝ → ℝ} (hf : SmoothNP f) {O : Set (X → ℝ)} (ho : openMarks O)
    (u : X → ℝ) (hu : simplex u) (S : Finset (X → ℝ)) (hne : u ∉ S)
    (hs : ∀ w ∈ S, simplex w) (c : (X → ℝ) → ℝ)
    (h : ∀ a ∈ O, ∑ w ∈ insert u S, c w * f (proj a w) = 0) : c u = 0 := by
  induction S using Finset.induction_on generalizing c f with
  | empty =>
    obtain ⟨a,ha⟩ := ho.2.1
    by_contra he
    apply hf.2 (proj a u) (proj_in (ho.2.2 a ha) hu) 0
    have ht : Tendsto (fun t => t - proj a u) (𝓝 (proj a u)) (𝓝 (0:ℝ)) := by
      simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (proj a u)) (𝓝 (proj a u))).sub_const (proj a u)
    filter_upwards [ht.eventually (shift_open ho.1 ha (fun _ => 1))] with t h'
    have hx := h _ h'
    simp [proj_shift, show proj (fun _ => 1) u = 1 by simpa [proj] using hu.2,he] at hx
    simpa [pe] using hx
  | @insert w S hw ih =>
    have hw' := hs w (mem_insert_self _ _)
    have hwu : w ≠ u := fun e => hne (e ▸ mem_insert_self w S)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hwu
    let v := fun j => (if j = i then 1 else 0) - w i
    have hv (b : X → ℝ) (hb : simplex b) : proj v b = b i - w i := by
      simp [proj, v, sub_mul, ite_mul, sum_sub_distrib, ← mul_sum, hb.2]
    have hp : proj v u ≠ 0 := by rw [hv _ hu]; exact sub_ne_zero.mpr hi.symm
    have hq : proj v w = 0 := by rw [hv _ hw',sub_self]
    have hs' : ∀ b ∈ insert u (insert w S), simplex b := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hu
      · exact hs _ hb
    have hd := vanish_deriv hf ho _ hs' c v h
    refine (mul_eq_zero.mp (ih hf.derived (fun e => hne (mem_insert_of_mem e))
      (fun b hb => hs b (mem_insert_of_mem hb)) (fun b => c b * proj v b) ?_)).resolve_right hp
    intro a ha
    have hh := hd a ha
    rw [insert_comm, sum_insert (by simp [hw,hwu]), hq, mul_zero, zero_mul, zero_add] at hh
    exact hh

end Info.Rank
