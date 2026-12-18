import Information.ScaleDirect
noncomputable section
open Finset Real
namespace Info.Scale
variable {p : ℝ}
theorem root_strict {X : Type} [Fintype X] (hp : 0 < p) (hne : p ≠ 1)
    (w z : X → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hz : ∀ i, 0 ≤ z i) (he : ∑ i, w i * z i ^ (1/p) = (∑ i, w i * z i) ^ (1/p))
    (j : X) : z j = ∑ i, w i * z i := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := (strictConvexOn_rpow ((lt_div_iff₀ hp).mpr (by simpa using h : 1*p < 1))).map_sum_eq_iff
      (fun i _ => hw i) hw1 (p:=z) (fun i _ => hz i)
    exact ht.mp he.symm j (mem_univ j)
  have ht := (strictConvexOn_rpow h).map_sum_eq_iff (fun i _ => hw i) hw1
    (p:=fun i => (z i)^(1/p)) (fun i _ => rpow_nonneg (hz i) _)
  have ha := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hw i).le (hz i)
  simp only [one_div] at he
  simp only [smul_eq_mul,one_div,he,rpow_inv_rpow ha hp.ne',rpow_inv_rpow (hz _) hp.ne'] at ht
  have hj := congrArg (fun a : ℝ => a^p) (ht.mp trivial j (mem_univ _))
  simpa only [rpow_inv_rpow ha hp.ne',rpow_inv_rpow (hz _) hp.ne'] using hj

theorem mix_unique {a b t : ℝ} (hp : 0 < p) (hne : p ≠ 1) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t^(1/p)*a^(1-1/p)+(1-t)^(1/p)*b^(1-1/p) = (a+b)^(1-1/p) ↔ t = a/(a+b) := by
  have hs := add_pos ha hb
  constructor
  · intro he
    let w (i : Bool) := if i then a/(a+b) else b/(a+b)
    let z (i : Bool) := if i then t/a else (1-t)/b
    have hw (i) : 0 < w i := by unfold w;split <;> positivity
    have hw1 : ∑ i, w i = 1 := by simp [Fintype.sum_bool,w];field_simp
    have hz (i) : 0 ≤ z i := by
      unfold z;split
      · exact div_nonneg ht.1 ha.le
      exact div_nonneg (sub_nonneg.mpr ht.2) hb.le
    have hz1 : ∑ i, w i * z i = 1/(a+b) := by
      simp only [Fintype.sum_bool,w,z,if_true,Bool.false_eq_true,if_false];field_simp;ring
    have hz2 : ∑ i, w i * z i^(1/p) = (∑ i, w i*z i)^(1/p) := by
      rw [hz1]
      apply mul_left_cancel₀ hs.ne'
      simp only [Fintype.sum_bool,w,z,if_true,Bool.false_eq_true,if_false]
      rw [mul_add,← mul_assoc,← mul_assoc (a+b) (b/(a+b)),mul_div_cancel₀ _ hs.ne',
        mul_div_cancel₀ _ hs.ne',mix_entry ht.1 ha,mix_entry (sub_nonneg.mpr ht.2) hb,
        mix_entry zero_le_one hs,one_rpow,one_mul]
      linarith
    have hh := root_strict hp hne w z hw hw1 hz hz2 true
    rw [hz1] at hh
    change t/a = 1/(a+b) at hh
    field_simp at hh ⊢
    linarith
  intro he
  rw [he,show 1-a/(a+b) = b/(a+b) by field_simp,mix_at ha hs,mix_at hb hs,
    ← add_div,rpow_sub hs,rpow_one]
end Info.Scale
