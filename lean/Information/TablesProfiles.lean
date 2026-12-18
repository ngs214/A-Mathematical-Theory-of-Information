import Information.Profiles
noncomputable section
open Finset
open scoped Classical
namespace Info
namespace Profile

theorem gain {C T : Type 1} {V : C → T → ℝ} {e : C → C → ℝ}
    (h : Exact V e) (A P J : C) :
    IsGreatest (Set.range fun F => increment V A J F - increment V A P F) (e P J) := by
  simp_rw [cancel]
  exact h P J

theorem monotone_gain {C T : Type 1} {V : C → T → ℝ} {e : C → C → ℝ}
    (h : Exact V e) (A P J : C) :
    (∀ F, increment V A J F ≤ increment V A P F) ↔ e P J ≤ 0 := by
  constructor
  · intro he
    obtain ⟨F,hf⟩ := (gain h A P J).1
    exact hf ▸ (sub_nonpos.mpr (he F))
  · intro he F
    exact sub_nonpos.mp (((gain h A P J).2 (Set.mem_range_self F)).trans he)

theorem same_gain {C T : Type 1} {V : C → T → ℝ} {e : C → C → ℝ}
    (h : Exact V e) (A P J : C) :
    increment V A P = increment V A J ↔ e P J ≤ 0 ∧ e J P ≤ 0 := by
  rw [← monotone_gain h A,← monotone_gain h A]
  exact ⟨fun he => ⟨fun F => (congrFun he F).ge,fun F => (congrFun he F).le⟩,
    fun he => funext fun F => le_antisymm (he.2 F) (he.1 F)⟩

theorem include_gain {C T : Type 1} {V : C → T → ℝ} {e : C → C → ℝ}
    (h : Exact V e) {A J : C} (he : e J A ≤ 0) (F : T) : 0 ≤ increment V A J F := by
  exact sub_nonneg.mpr (sub_nonpos.mp (((h J A).2 (Set.mem_range_self F)).trans he))
end Profile

namespace Bayes
open Tables
variable {S : Type} [Fintype S] [Nonempty S]

theorem err_nonpos (A B : Exp S) : err A B ≤ 0 ↔ Supplies Set.univ A.W B.W := by
  obtain ⟨_,h,⟨T,he⟩,k⟩ := comparison A.W B.W
  exact ⟨fun hh => k.mp (fun U _ _ D => sub_nonpos.mp ((h U D).trans hh)),
    fun hh => he.ge.trans (sub_nonpos.mpr (k.mpr hh _ T))⟩

theorem increment_iff (A P J : Exp S) :
    increment A P = increment A J ↔ Equivalent Set.univ P.W J.W := by
  rw [increment,increment,Profile.same_gain exact_gain,err_nonpos,err_nonpos]
  rfl

theorem supplements_iff (A J : Exp S) :
    supplements A J = {D | Supplies Set.univ (prod A D).W J.W} := by
  rw [supplements,Profile.sufficient_eq _ exact_gain]
  exact Set.ext fun _ => err_nonpos _ _

theorem nonnegative_increment {A J : Exp S} (h : Supplies Set.univ J.W A.W)
    (F : MatrixTest S) : 0 ≤ increment A J F :=
  Profile.include_gain exact_gain ((err_nonpos J A).mpr h) F
end Bayes

namespace Scale
theorem increment_iff (A P B : Chan) : increment A P = increment A B ↔ equiv P B := by
  have e (U V : Chan) : err U V ≤ 0 ↔ V ≤ U :=
    ⟨fun h => (err_zero U V).mp (le_antisymm h (err_nn _ _)),
      fun h => ((err_zero U V).mpr h).le⟩
  rw [increment,Profile.same_gain exact_gain,e,e]
  exact and_comm

theorem nonnegative_increment {A B : Chan} (h : A ≤ B) (F : Test) : 0 ≤ increment A B F :=
  Profile.include_gain exact_gain ((err_zero _ _).mpr h).le F
end Scale
end Info
