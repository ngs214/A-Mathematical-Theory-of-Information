import Information.AggStats
import Information.AggEndpoint
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Agg

def bill (t : ℝ) (A : Jobs) : ℝ :=
  ∑ j : Fin A.length, (A.get j).weight * (t + ((A.take (j.val+1)).map Job.time).sum)

theorem bill_eq (A : Jobs) (t : ℝ) : bill t A = completion t A := by
  induction A generalizing t with
  | nil => simp [bill,completion]
  | cons x A ih =>
    rw [completion,← ih]
    unfold bill
    exact (Fin.sum_univ_succ (n := A.length) (fun j => ((x::A).get j).weight *
      (t + (((x::A).take (j.val+1)).map Job.time).sum))).trans (by
      simp only [List.get_eq_getElem,Fin.val_zero,zero_add,List.getElem_cons_zero,
      List.take_succ_cons,List.take_zero,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,add_zero,Fin.val_succ,List.getElem_cons_succ];simp [add_assoc])

theorem prefix_min (A : Jobs) :
    IsLeast {v | ∃ B : Jobs, B.Perm A ∧
      ∑ j : Fin B.length, (B.get j).weight * ((B.take (j.val+1)).map Job.time).sum = v} (C A) := by
  have e (B : Jobs) : completion 0 B =
      ∑ j : Fin B.length, (B.get j).weight * ((B.take (j.val+1)).map Job.time).sum := by
    simp [← bill_eq,bill]
  simpa only [e] using C_min A

theorem singleton_scale {F : Score} (hn : F [unit] = 0) (ha : AxA F) (t x : W) :
    F [times t x] - F [x] = a F * logb 2 t.val := by
  rw [(axA_iff hn).mp ha,(axA_iff hn).mp ha]
  change a F * logb 2 (t.val * x.val) - _ = _
  rw [logb_mul t.property.ne' x.property.ne',mul_add,add_sub_cancel_right]

variable {J : List Pair → ℝ}

theorem Admissible.separate (h : Admissible J) (A : List Pair) (he : A ≠ []) :
    J A = (A.map (fun u => J [u])).sum := by
  rw [h.sum he]
  simp only [Z,h.single]

theorem Admissible.scaled (h : Admissible J) (x y : Pair) :
    let u := represent h [x] (by simp)
    let v := represent h [y] (by simp)
    J [prod x y] = J [prod (diag u) y] ∧ J [prod (diag u) y] = J [diag (times u v)] := by
  dsimp only
  rw [h.mul,h.mul,h.calibrated,h.calibrated]
  exact ⟨rfl,rfl⟩

theorem Admissible.from_ratio (h : Admissible J) (x : Pair) :
    J [x] = x.2.val * J [(ratio x.1 x.2,unit)] := by
  rw [h.single,h.power,term_ratio]
  rfl

theorem invisible_probability {I : Type} [Fintype I] (P Q : Law I) :
    Q.mass (univ.filter (fun i => P.p i = 0)) = 1 - firstLimit P Q := by
  rw [eq_sub_iff_add_eq,Law.mass,← Q.total,firstLimit,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rcases (P.nonneg i).eq_or_lt with h|h
    · simp [h.symm]
    · simp [h.ne',h]

end Info.Agg
