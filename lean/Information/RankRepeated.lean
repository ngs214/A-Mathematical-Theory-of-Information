import Information.RankReveal
import Information.Incidence

/-! T7(i), necessity. The simulation coupling carries every nonzero ray
    to some ray on the other side. A repeated nonsingleton support would
    force a finite set of rays to inject into a proper subset of itself. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X] [Nonempty X] {A B : Exp X}

lemma common_support (h : allFactors A) (y z : A.Y) (i j : X) (hne : i ≠ j)
    (hi : i ∈ branch A.W y) (hj : j ∈ branch A.W y)
    (hi' : i ∈ branch A.W z) (hj' : j ∈ branch A.W z) :
    branch A.W z ⊆ branch A.W y := by
  obtain ⟨B,hB⟩ := reveal_factor A h y
  intro k hk
  by_contra hn
  have eq (t : X) (ht : t ∈ branch A.W z) : B.W t = B.W k := by
    by_cases he : t = k
    · rw [he]
    by_contra he'
    exact hn ((reveal_pair hB t k he z ht hk).mp he').2
  exact (reveal_pair hB i j hne y hi hj).mpr ⟨hi,hj⟩ ((eq i hi').trans (eq j hj').symm)

omit [Nonempty X] in
lemma iso_ray (h : iso A B) (y : A.Y) (i : X) (hi : 0 < (A.W i).p y) :
    ∃ z : B.Y, ∃ c : ℝ, 0 < c ∧ ∀ j, (A.W j).p y = c * (B.W j).p z := by
  obtain ⟨D,E,he⟩ := coupling h
  obtain ⟨z,hz⟩ := law_live (D y)
  have hh := mul_pos hi hz
  rw [he i (Set.mem_univ _)] at hh
  refine ⟨z,_,div_pos (pos_of_mul_pos_right hh ((B.W i).nonneg _)) hz,fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hz.ne',mul_comm ((E z).p y),he j (Set.mem_univ _)]

lemma no_repeated (hr : reducedExp A) (ha : allFactors A) (y v : A.Y)
    (hv : branch A.W v = branch A.W y) (i j : X) (hne : i ≠ j)
    (hi : i ∈ branch A.W y) (hj : j ∈ branch A.W y) : v = y := by
  by_contra hn
  obtain ⟨B,hB⟩ := reveal_factor A ha y
  have vpos (x : X) (hx : x ∈ branch A.W y) :
      0 < ((reveal A y).W x).p (v,none) := by
    have h : 0 < (A.W x).p v := (show x ∈ branch A.W v by rw [hv]; exact hx)
    simpa [reveal,refineExp,linked,Info.Law.pure,hn] using h
  obtain ⟨⟨_,b⟩,c,hc,he⟩ := iso_ray (Equivalent.symm hB) _ i (vpos i hi)
  have hbp (x : X) (hx : x ∈ branch A.W y) : 0 < (B.W x).p b := by
    have hh := vpos x hx
    rw [he x] at hh
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hh hc.le) ((A.W x).nonneg _)
  let U := {z : A.Y // branch A.W z = branch A.W y}
  have lifting (z : U) : ∃ w : U, w.val ≠ y ∧ ∃ t : ℝ, 0 < t ∧
      ∀ x, (A.W x).p z.val * (B.W x).p b = t * (A.W x).p w.val := by
    have zp (x : X) (hx : x ∈ branch A.W y) : 0 < ((joinE A B).W x).p (z.val,b) :=
      mul_pos (show 0 < (A.W x).p z.val from (show x ∈ branch A.W z.val by rw [z.2]; exact hx))
        (hbp x hx)
    obtain ⟨⟨w,d⟩,t,ht,hwe⟩ := iso_ray hB _ i (zp i hi)
    have wp (x : X) (hx : x ∈ branch A.W y) : x ∈ branch A.W w ∧
        (if w = y then some x else none) = d := by
      have hh := zp x hx
      rw [hwe x] at hh
      have hw := pos_of_mul_pos_right hh ht.le
      change 0 < (A.W x).p w * (Info.Law.pure (if w = y then some x else none)).p d at hw
      refine ⟨pos_of_mul_pos_left hw (Info.Law.nonneg _ _),?_⟩
      by_contra h
      simp [Info.Law.pure,h] at hw
    have hw : w ≠ y := by
      intro hw
      have hh := (wp i hi).2.trans (wp j hj).2.symm
      simp [hw,hne] at hh
    have hd : d = none := by simpa [hw] using (wp i hi).2.symm
    refine ⟨⟨w,Set.Subset.antisymm
      (common_support ha _ _ _ _ hne hi hj (wp i hi).1 (wp j hj).1)
      (fun x hx => (wp x hx).1)⟩,hw,t,ht,fun x => ?_⟩
    simpa [joinE,Bayes.prod,Info.Law.prod,reveal,refineExp,linked,Info.Law.pure,hw,hd] using hwe x
  choose f hf t ht he' using lifting
  have inj : Function.Injective f := by
    intro z u he
    apply Subtype.ext
    apply hr.2
    refine ⟨_,div_pos (ht z) (ht u),fun x => ?_⟩
    by_cases hx : x ∈ branch A.W y
    · apply mul_right_cancel₀ (hbp x hx).ne'
      rw [mul_assoc,he' z x,he' u x,he,← mul_assoc,div_mul_cancel₀ _ (ht u).ne']
    · have hz (w : U) : (A.W x).p w.val = 0 :=
        le_antisymm (le_of_not_gt (fun h' => hx (w.2 ▸ (show x ∈ branch A.W w.val from h'))))
          ((A.W x).nonneg _)
      rw [hz z,hz u,mul_zero]
  obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp inj) ⟨y,rfl⟩
  exact hf z (congrArg Subtype.val hz)

end Info.Rank
