import Information.Experiment
import Information.ScaleOps
import Information.First
noncomputable section
open Finset
open scoped Classical
namespace Info

structure MatrixTest (X : Type) [Fintype X] where
  U : Type
  [fu : Fintype U]
  [nu : Nonempty U]
  F : X → U → ℝ
  nonneg : ∀ x u, 0 ≤ F x u
  norm : N F ≤ 1
attribute [instance] MatrixTest.fu MatrixTest.nu

namespace Profile
variable {C T : Type 1} (V : C → T → ℝ) (join : C → C → C)

def increment (A J : C) (F : T) := V J F - V A F
def sufficient (A J : C) := {D : C | ∀ F, increment V A J F ≤ increment V A (join A D) F}
def discrepancy (A J P : C) := sSup (Set.range fun F => |increment V A J F - increment V A P F|)
def radius (A J : C) := sInf (Set.range fun D => discrepancy V A J (join A D))

theorem chain (A P J : C) (F : T) :
    increment V A J F = increment V A P F + increment V P J F := by unfold increment; ring

theorem cancel (A P J : C) (F : T) :
    increment V A J F - increment V A P F = V J F - V P F := by unfold increment; ring

def Exact (e : C → C → ℝ) :=
  ∀ A B, IsGreatest (Set.range fun F => V B F - V A F) (e A B)

variable {V} {e : C → C → ℝ}
theorem discrepancy_eq (h : Exact V e) (A J P : C) :
    discrepancy V A J P = max (e P J) (e J P) := by
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total (e P J) (e J P) with hl|hl
    · obtain ⟨x,hx⟩ := (h J P).1
      have he := (h P J).2 (Set.mem_range_self x)
      refine ⟨x,?_⟩
      dsimp at hx he ⊢
      rw [cancel,max_eq_right hl,abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨x,hx⟩ := (h P J).1
      have he := (h J P).2 (Set.mem_range_self x)
      refine ⟨x,?_⟩
      dsimp at hx he ⊢
      rw [cancel,max_eq_left hl,abs_of_nonneg (by linarith)]
      exact hx
  · rintro _ ⟨x,rfl⟩
    dsimp
    rw [cancel]
    have hl := (h P J).2 (Set.mem_range_self x)
    have hr := (h J P).2 (Set.mem_range_self x)
    exact abs_le.mpr ⟨by linarith [le_max_right (e P J) (e J P)],hl.trans (le_max_left _ _)⟩

theorem radius_eq (h : Exact V e) (A J : C) :
    radius V join A J = sInf (Set.range fun D => max (e (join A D) J) (e J (join A D))) := by
  simp only [radius,discrepancy_eq h]

theorem sufficient_eq (h : Exact V e) (A J : C) :
    sufficient V join A J = {D | e (join A D) J ≤ 0} := by
  ext D
  constructor
  · intro hd
    obtain ⟨F,hf⟩ := (h (join A D) J).1
    have hh := hd F
    change V J F - V (join A D) F = _ at hf
    unfold increment at hh
    exact hf.ge.trans (by linarith)
  · intro hd F
    have hh := (h (join A D) J).2 (Set.mem_range_self F)
    exact sub_le_sub (sub_nonpos.mp (hh.trans hd)) le_rfl

end Profile

namespace Scale
structure Test where
  X : Type
  [fx : Fintype X]
  test : MatrixTest X
attribute [instance] Test.fx
def eval (A : Chan) (t : Test) := H A.W t.test.F
abbrev increment := Profile.increment eval
abbrev supplements := Profile.sufficient eval times
abbrev radius := Profile.radius eval times

theorem empty_val {X U : Type} [Fintype X] [IsEmpty X] [Fintype U] [Nonempty U]
    (A : Chan) (F : X → U → ℝ) : H A.W F = 0 := by
  obtain ⟨C,_,hc⟩ := H_attain A.W F
  rw [hc]; simp [dot]

theorem exact_gain : Profile.Exact eval err := by
  intro A B
  constructor
  · obtain ⟨D,hD⟩ := (unrestricted A.W B.W).2.2.1
    exact ⟨⟨B.X,⟨B.Y,D.matrix,D.nonneg,D.norm⟩⟩,hD⟩
  · rintro _ ⟨t,rfl⟩
    rcases isEmpty_or_nonempty t.X with he|he
    · simp only [eval,empty_val,sub_self]; exact err_nn _ _
    · have h := (full_upper 1 zero_le_one A.W B.W t.test.F t.test.nonneg).trans
        (mul_le_of_le_one_left (err_nn A B) t.test.norm)
      rw [one_mul] at h
      exact h

theorem supplements_eq (A B : Chan) : supplements A B = {D | B ≤ times A D} := by
  rw [supplements,Profile.sufficient_eq _ exact_gain]
  ext D
  exact ⟨fun h => (err_zero _ _).mp (le_antisymm h (err_nn _ _)),fun h => ((err_zero _ _).mpr h).le⟩
end Scale

namespace Bayes
structure Exp (S : Type) where
  Y : Type
  [fy : Fintype Y]
  [ny : Nonempty Y]
  W : Channel S Y
attribute [instance] Exp.fy Exp.ny
variable {S : Type} [Fintype S] [Nonempty S]
def prod (A B : Exp S) : Exp S := ⟨A.Y × B.Y,fun s => (A.W s).prod (B.W s)⟩
def eval (A : Exp S) (t : MatrixTest S) := value A.W t.F
def err (A B : Exp S) := error A.W B.W
abbrev increment (A B : Exp S) := Profile.increment eval A B
abbrev supplements (A B : Exp S) := Profile.sufficient eval prod A B
abbrev radius (A B : Exp S) := Profile.radius eval prod A B

theorem exact_gain : Profile.Exact (eval (S := S)) err := by
  intro A B
  obtain ⟨hm,_,⟨D,hd⟩,_⟩ := comparison A.W B.W
  constructor
  · exact ⟨⟨B.Y,D.matrix,D.nonneg,D.norm⟩,hd⟩
  · rintro _ ⟨T,rfl⟩
    obtain ⟨C,hc,he⟩ := (game A.W B.W).1.1
    have hn := (worst_nonneg 1 B.W C).trans_eq he.symm
    obtain ⟨d,h⟩ := at_peak (fun d : B.Y → T.U => dot T.F (groupOut B.W d))
    have hs : Tables.Supplies Set.univ C (groupOut C d) := by
      refine ⟨fun z => Law.pure (d z),fun s _ u => ?_⟩
      simp [groupOut,Law.map,Law.pure,mul_ite]
    apply le_trans (sub_le_sub h.le (achieves _ _ (hc.trans hs) _))
    unfold groupOut
    rw [dot_map,dot_map,dot,dot,← sum_sub_distrib]
    apply le_trans _ (mul_le_of_le_one_left hn T.norm)
    rw [N,sum_mul]
    refine sum_le_sum fun s _ => ?_
    have hr := reward_row (B.W s) (C s) 1 (fun z => T.F s (d z))
      (fun _ => T.nonneg _ _) (peak (T.F s))
      ((T.nonneg s (Classical.arbitrary T.U)).trans (le_peak _ _)) (fun _ => le_peak _ _)
      _ (fun E => (le_peak (test 1 B.W C) (s,E)).trans_eq he.symm)
    simpa only [one_mul] using hr
end Bayes
end Info
