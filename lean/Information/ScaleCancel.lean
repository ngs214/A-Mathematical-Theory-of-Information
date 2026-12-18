import Information.ScaleSuccess
import Information.ScaleRing
import Information.ScaleExact

noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale
variable {A B : Chan}

def skipRight {X : Type} (a : X) : X ⊕ (J 1).X → X := Sum.elim id (fun _ => a)

theorem cancel_single (h : plus B (J 1) ≤ plus A (J 1)) : B ≤ A := by
  obtain ⟨R,fR,p,e,d,hr⟩ := h
  let x₀ := Classical.arbitrary A.X
  let y₀ := Classical.arbitrary B.Y
  let Y : (plus B (J 1)).Y → B.Y := skipRight y₀
  let f (r : R) (x : B.X) := skipRight (skipRight x₀ (e r (inr (0:Fin 1)))) (e r (inl x))
  let g (r : R) (y : A.Y) := skipRight (Y (d r (inr (0:Fin 1)))) (d r (inl y))
  have he (r : R) (hp : 0 < p.p r) (x : B.X)
      (z : (plus A (J 1)).Y) (hz : 0 < ((plus A (J 1)).W (e r (inl x))).p z) :
      ∃ y : B.Y, d r z = inl y := by
    have hd := sim_support (A:=plus B (J 1)) (B:=plus A (J 1)) p e d hr hp (x:=inl x) hz
    generalize d r z = s at *
    change B.Y ⊕ (J 1).Y at s
    cases s with
    | inl y => exact ⟨y,rfl⟩
    | inr i => rw [lr] at hd; exact (lt_irrefl _ hd).elim
  have hk (r : R) (hp : 0 < p.p r)
      (z : (plus A (J 1)).Y) (hz : 0 < ((plus A (J 1)).W (e r (inr (0:Fin 1)))).p z) :
      d r z = inr (0:Fin 1) := by
    have hd := sim_support (A:=plus B (J 1)) (B:=plus A (J 1)) p e d hr hp (x:=inr (0:Fin 1)) hz
    generalize d r z = s at *
    change B.Y ⊕ (J 1).Y at s
    cases s with
    | inl y => rw [rl] at hd; exact (lt_irrefl _ hd).elim
    | inr i => exact congrArg inr (Fin.eq_zero i)
  have h0 : 0 < ((plus A (J 1)).W (inr (0:Fin 1))).p (inr (0:Fin 1)) := by
    rw [rr]
    simp [J,idChan,Law.pure]
  apply from_avg p f g
  intro x w
  have hl := through_avg (A:=plus A (J 1)) (B:=plus B (J 1)) p e d hr (inl x) (w ∘ Y)
  rw [left_eval] at hl
  refine hl.trans (avg_congr p ?_)
  intro r hp
  dsimp only [f]
  generalize hx : e r (inl x) = a
  change A.X ⊕ (J 1).X at a
  cases a with
  | inl i =>
    rw [left_eval]
    apply avg_congr
    intro y hy
    obtain ⟨z,hz⟩ := he r hp x (inl y) (by rw [hx,ll];exact hy)
    simp [g,hz,Y,skipRight]
  | inr j =>
    have hj : j = (0:Fin 1) := Fin.eq_zero j
    subst j
    obtain ⟨z,hz⟩ := he r hp x (inr (0:Fin 1)) (by rw [hx];exact h0)
    rw [right_eval]
    generalize hi : e r (inr (0:Fin 1)) = a
    change A.X ⊕ (J 1).X at a
    cases a with
    | inr j =>
      have hj : j = (0:Fin 1) := Fin.eq_zero j
      subst j
      have hh := hk r hp (inr (0:Fin 1)) (by rw [hi];exact h0)
      exact (Sum.inl_ne_inr (hz.symm.trans hh)).elim
    | inl i =>
      have hh : avg ((J 1).W (0:Fin 1)) (fun y => ((w ∘ Y) ∘ d r) (inr y)) = w z := by
        simpa [J,idChan,Law.pure,avg,ite_mul,hz,Y,skipRight] using
          (show w z = w z from rfl)
      apply hh.trans
      rw [← avg_const (A.W i) (w z)]
      apply avg_congr
      intro y hy
      have hd := hk r hp (inl y) (by rw [hi,ll];exact hy)
      simp [g,Y,skipRight,hd,hz]

theorem reference_sum (n : ℕ+) : equiv (J (n+1)) (plus (J 1) (J n)) := by
  apply Algebra.cls_eq.mp
  have he (m : ℕ+) : cls (J m) = m.val • (1:Algebra) := by
    rw [← one_mul (cls (J m)),Algebra.one_ref,Algebra.tag_mul,Algebra.tag_add]
  rw [← Algebra.cls_add,he (n+1),he n,← Algebra.one_ref]
  change (n.val+1) • (1:Algebra) = _
  rw [succ_nsmul,add_comm]

theorem sum_cancel (A B : Chan) (c : ℕ+) :
    plus B (J c) ≤ plus A (J c) ↔ B ≤ A := by
  refine ⟨?_,fun h => plus_mono h le_rfl⟩
  induction c using PNat.recOn generalizing A B with
  | one => exact cancel_single
  | succ n ih =>
    intro h
    apply cancel_single
    apply ih
    exact (plus_assoc _ _ _).1.trans ((plus_mono le_rfl (reference_sum n).2).trans
      (h.trans ((plus_mono le_rfl (reference_sum n).1).trans (plus_assoc _ _ _).2)))

theorem one_calibration {f : Chan → ℝ} (hf : Monotone f) (ha : Additive f) (h : f (J 1) = 1) :
    M f := by
  refine ⟨⟨hf,?_⟩,ha⟩
  intro n
  change f (J n) = (n.val:ℝ)
  induction n using PNat.recOn with
  | one => simpa
  | succ n ih =>
    rw [mono_eq hf (reference_sum _),ha,h,ih,PNat.add_coe,Nat.cast_add,add_comm]
    simp

theorem a_congr {X Y : Chan} (he : equiv X Y) : a X = a Y :=
  (a_mono he.1).antisymm (a_mono he.2)

theorem no_exact_division :
    (∀ X : Chan, (a (times (J 2) X)).val = 2 * (a X).val ∧
      ¬ equiv (times (J 2) X) (J 3)) ∧ J 3 ≤ times (J 2) (J 2) := by
  have ha (X : Chan) : (a (times (J 2) X)).val = 2 * (a X).val := by
    rw [a_congr (eqv_trans (times_comm _ _) (times_tag X _)),a_tag];rfl
  constructor
  · intro X
    refine ⟨ha X,fun h => ?_⟩
    have hh := ha X
    rw [a_congr h,a_ref] at hh
    change 3 = _ at hh
    omega
  · apply (lower_iff _ _).mpr
    change 3 ≤ (a _).val
    rw [ha,a_ref]
    decide

end Info.Scale
