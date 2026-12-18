import Information.Basic
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def peak (x : J → ℝ) := univ.sup' univ_nonempty x
theorem peak_le (x : J → ℝ) {r : ℝ} (h : ∀ j, x j ≤ r) : peak x ≤ r :=
  sup'_le _ _ (fun j _ => h j)
theorem le_peak (x : J → ℝ) (j : J) : x j ≤ peak x :=
  le_sup' x (mem_univ j)
theorem at_peak (x : J → ℝ) : ∃ j, peak x = x j := by
  obtain ⟨j,_,h⟩ := exists_mem_eq_sup' univ_nonempty x
  exact ⟨j,h⟩

theorem peak_cont : Continuous (peak (J := J)) := by
  suffices ∀ (s : Finset J) (h : s.Nonempty),
      Continuous (fun x : J → ℝ => s.sup' h x) from this _ _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    intro h
    rcases s.eq_empty_or_nonempty with he|hne
    · subst s
      simpa using (continuous_apply a : Continuous (fun x : J → ℝ => x a))
    · simp only [sup'_insert hne]
      exact (continuous_apply a).max (ih hne)

omit [Nonempty I] [Nonempty J] in
theorem mixed_convex (a : I → J → ℝ) :
    Convex ℝ {x : J → ℝ | ∃ p : Law I, ∀ j, x j = ∑ i, p.p i * a i j} := by
  rintro x ⟨p,hp⟩ y ⟨q,hq⟩ u v hu hv huv
  let r : Law I := ⟨fun i => u*p.p i + v*q.p i,fun i =>
    add_nonneg (mul_nonneg hu (p.nonneg i)) (mul_nonneg hv (q.nonneg i)), by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.total,q.total,mul_one,mul_one,huv]⟩
  refine ⟨r,fun j => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,hq,r,add_mul,
    sum_add_distrib,mul_assoc,mul_sum]

/-- A separating functional of the strict lower orthant can be normalized to a law. -/
theorem orthant {v u : ℝ} (f : (J → ℝ) →L[ℝ] ℝ)
    (h : ∀ x : J → ℝ, (∀ j, x j < v) → f x < u)
    (x : J → ℝ) (hx : u ≤ f x) :
    ∃ p : Law J, ∀ y : J → ℝ, u ≤ f y → v ≤ ∑ j, p.p j * y j := by
  let w (j : J) := f (Pi.single j 1)
  have rep (y : J → ℝ) : f y = ∑ j, w j * y j := by
    have he : y = ∑ j, y j • (Pi.single j (1:ℝ) : J → ℝ) := by
      ext k
      simp [sum_apply,Pi.single_apply,mul_ite]
    calc
      f y = f (∑ j, y j • (Pi.single j (1:ℝ) : J → ℝ)) := congrArg f he
      _ = _ := by simp [map_sum,w,mul_comm]
  let b := fun _ : J => v - 1
  have hb := h b (fun _ => by dsimp [b]; linarith)
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    by_contra! hj
    let c := (u - f b) / w j
    have hc : c < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hb) hj
    have h' := h (b + c • (Pi.single j (1:ℝ) : J → ℝ)) (by
      intro k
      simp only [b,Pi.add_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
      split <;> linarith)
    rw [map_add, map_smul,smul_eq_mul] at h'
    have hu : c * w j = u - f b := div_mul_cancel₀ _ hj.ne
    change f b + c * w j < u at h'
    linarith
  let z := ∑ j, w j
  have hz : 0 < z := by
    by_contra ha
    have hbad : z ≤ 0 := le_of_not_gt ha
    have he : ∀ j, w j = 0 := fun j => le_antisymm
      ((single_le_sum (f := w) (fun i _ => hw i) (mem_univ j)).trans hbad) (hw j)
    rw [rep] at hb hx
    simp [he] at hb hx
    linarith
  have hbound : v ≤ u / z := by
    apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    have hu := h (fun _ => r) (fun _ => hr)
    rw [rep,← sum_mul,mul_comm] at hu
    exact (le_div_iff₀ hz).mpr hu.le
  refine ⟨⟨fun j => w j / z,fun j => div_nonneg (hw j) hz.le,
    by rw [← sum_div]; exact div_self hz.ne'⟩,fun y hy => ?_⟩
  apply hbound.trans
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [rep] at hy
  exact div_le_div_of_nonneg_right hy hz.le

theorem minimax (a : I → J → ℝ) :
    ∃ (v : ℝ) (p : Law I) (q : Law J),
      (∀ j, ∑ i, p.p i * a i j ≤ v) ∧
      (∀ i, v ≤ ∑ j, q.p j * a i j) := by
  let g (p : I → ℝ) (j : J) := ∑ i, p i * a i j
  have cg : Continuous g := continuous_pi fun j =>
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  let r := Law.pure (Classical.arbitrary I)
  obtain ⟨w,hw,hm⟩ := (isCompact_stdSimplex I).exists_isMinOn
    ⟨r.p, r.nonneg, r.total⟩ (peak_cont.comp cg).continuousOn
  let v := peak (g w)
  let K := {x : J → ℝ | ∃ p : Law I, ∀ j, x j = ∑ i, p.p i * a i j}
  let O := {x : J → ℝ | ∀ j, x j < v}
  have co : Convex ℝ O := by
    intro x hx y hy u t hu ht he j
    exact convex_Iio (𝕜 := ℝ) v (hx j) (hy j) hu ht he
  have op : IsOpen O := by
    unfold O
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j) continuous_const
  have disj : Disjoint O K := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p,hp⟩
    have hl : v ≤ peak (g p.p) := hm (show p.p ∈ stdSimplex ℝ I from ⟨p.nonneg,p.total⟩)
    obtain ⟨j,hj⟩ := at_peak (g p.p)
    exact (not_lt_of_ge (hl.trans_eq hj)) (by rw [← show x j = g p.p j from hp j]; exact hx j)
  obtain ⟨f,u,hf,hk⟩ := geometric_hahn_banach_open co op (mixed_convex a) disj
  have hk' (i : I) : u ≤ f (a i) := hk _ ⟨Law.pure i, fun j => by simp [Law.pure,ite_mul]⟩
  obtain ⟨q,hq⟩ := orthant (v := v) f hf _ (hk' (Classical.arbitrary I))
  exact ⟨v,⟨w,hw.1,hw.2⟩,q,le_peak (g w),fun i => hq _ (hk' i)⟩
end Info
