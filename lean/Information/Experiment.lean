import Information.Unrestricted
import Information.Tables
noncomputable section
open Finset
open scoped Classical
namespace Info.Bayes
open Tables
variable {S Y Z U : Type} [Fintype S] [Fintype Y] [Fintype Z] [Fintype U]
    [Nonempty S] [Nonempty Z] [Nonempty U]

def value (A : Channel S Y) (F : S → U → ℝ) :=
  peak fun d : Y → U => dot F (groupOut A d)

def error (A : Channel S Y) (B : Channel S Z) :=
  sInf {v | ∃ C : Channel S Z, Supplies Set.univ A C ∧ v = worst 1 B C}

theorem mix (A : Channel S Y) (C : Channel S Z) :
    Supplies Set.univ A C ↔
    ∃ w : Law (Y → Z), ∀ s z, (C s).p z = (combine w (groupOut A) s).p z := by
  constructor
  · rintro ⟨D,hD⟩
    refine ⟨Scale.table D,fun s z => ?_⟩
    rw [hD s (Set.mem_univ _)]
    simp only [show ∀ y z, (D y).p z = ((Scale.table D).map (fun f => f y)).p z from Scale.table_realizes D,Law.map,groupOut,combine,mul_sum,mul_ite,mul_zero,id_eq]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  · rintro ⟨w,hw⟩
    refine ⟨fun y => w.map (fun f => f y),fun s _ z => ?_⟩
    rw [hw]
    simp only [combine,groupOut,Law.map,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

theorem achieves (A : Channel S Y) (C : Channel S U)
    (h : Supplies Set.univ A C) (F : S → U → ℝ) : dot F C ≤ value A F := by
  obtain ⟨w,hw⟩ := (mix A C).mp h
  rw [show dot F C = dot F (combine w (groupOut A)) by simp only [dot,hw],mixed_dot]
  exact w.avg_le _ (le_peak _)

theorem game (A : Channel S Y) (B : Channel S Z) :
    IsLeast {v | ∃ C : Channel S Z, Supplies Set.univ A C ∧ v = worst 1 B C} (error A B) ∧
    ∃ D : Task S Z, error A B ≤ value B D.matrix - value A D.matrix := by
  obtain ⟨v,p,q,hp,hq⟩ := minimax (fun r : Y → Z => test 1 B (groupOut A r))
  let P := combine p (groupOut A)
  have hP : Supplies Set.univ A P := (mix _ _).mpr ⟨p,fun _ _ => rfl⟩
  let D := eventTask q
  have hd (C : Channel S Z) (hc : Supplies Set.univ A C) :
      v ≤ ∑ j, q.p j * test 1 B C j := by
    obtain ⟨w,hw⟩ := (mix _ _).mp hc
    have he (j) : test 1 B C j = ∑ r, w.p r * test 1 B (groupOut A r) j := by
      rw [← mixed_test]
      simp only [test,short,Law.mass,hw]
    simp only [he,mul_sum]
    rw [sum_comm]
    calc
      v = ∑ r, w.p r * v := by rw [← sum_mul,w.total,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun r _ => ?_
        apply (mul_le_mul_of_nonneg_left (hq r) (w.nonneg r)).trans
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have lb (C : Channel S Z) (hc : Supplies Set.univ A C) : v ≤ worst 1 B C :=
    (hd C hc).trans (q.avg_le _ (le_peak _))
  have hs : IsLeast {v | ∃ C : Channel S Z, Supplies Set.univ A C ∧ v = worst 1 B C} v := by
    refine ⟨⟨P,hP,le_antisymm (lb P hP) (peak_le _ ?_)⟩,?_⟩
    · intro j
      unfold P
      rw [mixed_test]
      exact hp j
    · rintro _ ⟨C,hc,rfl⟩
      exact lb _ hc
  rw [show error A B = v from hs.csInf_eq]
  refine ⟨hs,D,?_⟩
  obtain ⟨d,he⟩ := at_peak (fun d : Y → Z => dot D.matrix (groupOut A d))
  have hu : dot D.matrix B ≤ value B D.matrix := achieves _ _ (Supplies.refl _ _) _
  apply le_trans _ (sub_le_sub hu he.le)
  apply (hq d).trans_eq
  simp only [D,event_dot,test,short,one_mul,mul_sub,sum_sub_distrib]

theorem comparison (A : Channel S Y) (B : Channel S Z) :
    IsLeast {v | ∃ C : Channel S Z, Supplies Set.univ A C ∧
      v = peak (fun s => TV (B s) (C s))} (error A B) ∧
    (∀ (U : Type) [Fintype U] [Nonempty U], ∀ D : Task S U,
      value B D.matrix - value A D.matrix ≤ error A B) ∧
    (∃ D : Task S Z, value B D.matrix - value A D.matrix = error A B) ∧
    ((∀ (U : Type) [Fintype U] [Nonempty U], ∀ D : Task S U,
      value B D.matrix ≤ value A D.matrix) ↔ Supplies Set.univ A B) := by
  obtain ⟨hm,D,hD⟩ := game A B
  obtain ⟨C,hc,he⟩ := hm.1
  have hn := (worst_nonneg 1 B C).trans_eq he.symm
  have bound (U : Type) [Fintype U] [Nonempty U] (T : Task S U) :
      value B T.matrix - value A T.matrix ≤ error A B := by
    obtain ⟨d,hd⟩ := at_peak (fun d : Z → U => dot T.matrix (groupOut B d))
    have hs : Supplies Set.univ C (groupOut C d) := by
      refine ⟨fun z => Law.pure (d z),fun s _ u => ?_⟩
      simp [groupOut,Law.map,Law.pure,mul_ite]
    apply le_trans (sub_le_sub hd.le (achieves _ _ (hc.trans hs) _))
    unfold groupOut
    rw [dot_map,dot_map,dot,dot,← sum_sub_distrib]
    calc
      _ ≤ ∑ s, T.prior.p s * error A B := by
        refine sum_le_sum fun s _ => ?_
        have h := reward_row (B s) (C s) 1 (fun z => T.matrix s (d z))
          (fun _ => T.nonneg _ _) _ (T.prior.nonneg s)
          (fun z => mul_le_of_le_one_right (T.prior.nonneg _) (T.bound s (d z)).2)
          _ (fun E => (le_peak (test 1 B C) (s,E)).trans_eq he.symm)
        simpa only [one_mul] using h
      _ = _ := by rw [← sum_mul,T.prior.total,one_mul]
  refine ⟨by simpa only [worst_tv] using hm,bound,⟨D,le_antisymm (bound _ D) hD⟩,?_,?_⟩
  · intro h
    have hz := le_antisymm (hD.trans (sub_nonpos.mpr (h _ D))) hn
    rw [(zero_worst B C).mp (he.symm.trans hz)]
    exact hc
  · intro h U fU nU T
    have hl := hm.2 (show worst 1 B B ∈ _ from ⟨B,h,rfl⟩)
    exact sub_nonpos.mp ((bound _ T).trans (hl.trans_eq ((zero_worst B B).mpr rfl)))
end Info.Bayes
