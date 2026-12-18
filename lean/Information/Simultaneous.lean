import Information.Unrestricted

noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y X J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype J]
    [Nonempty I] [Nonempty J] {U : J → Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)]

def weighted (p : Law X) (f : ∀ j, X → U j → ℝ) (q : Law J) (x : X) (a : ∀ j, U j) :=
  p.p x * ∑ j, q.p j * f j x (a j)

def component (p : Law X) (f : ∀ j, X → U j → ℝ) (j : J) (x : X) (a : ∀ j, U j) :=
  p.p x * f j x (a j)

theorem weighted_dot (p : Law X) (f : ∀ j, X → U j → ℝ) (q : Law J)
    (C : Channel X (∀ j, U j)) :
    dot (weighted p f q) C = ∑ j, q.p j * dot (component p f j) C := by
  simp only [dot,weighted,component,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem simultaneous (W : Channel I Y) (p : Law X) (f : ∀ j, X → U j → ℝ)
    (s : J → ℝ) :
    (∃ C : Channel X (∀ j, U j), Sim W C ∧ ∀ j, s j ≤ dot (component p f j) C) ↔
    ∀ q : Law J, ∑ j, q.p j * s j ≤ H W (weighted p f q) := by
  constructor
  · rintro ⟨C,hc,hs⟩ q
    apply le_trans _ (through _ hc)
    rw [weighted_dot]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hs j) (q.nonneg _)
  · intro h
    obtain ⟨v,w,q,hw,hq⟩ := minimax (fun (r : Rule I Y X (∀ j, U j)) (j : J) =>
      s j - dot (component p f j) (play W r))
    have hv : v ≤ 0 := by
      obtain ⟨r,hr⟩ := at_peak (fun r : Rule I Y X (∀ j, U j) => dot (weighted p f q) (play W r))
      have hs := (h q).trans_eq hr
      rw [weighted_dot] at hs
      apply (hq r).trans
      rw [show (∑ j, q.p j * (s j - dot (component p f j) (play W r))) =
        (∑ j, q.p j * s j) - ∑ j, q.p j * dot (component p f j) (play W r)
          by simp only [mul_sub,sum_sub_distrib]]
      exact sub_nonpos.mpr hs
    refine ⟨combine w (play W),(sim_mix _ _).mpr ⟨w,fun _ _ => rfl⟩,fun j => ?_⟩
    have hm := (hw j).trans hv
    simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total,one_mul] at hm
    rw [mixed_dot]
    exact sub_nonpos.mp hm

theorem component_score (p : Law X) (f : ∀ j, X → U j → ℝ)
    (j : J) (C : Channel X (∀ j, U j)) :
    dot (fun x u => p.p x * f j x u) (groupOut C (fun a => a j)) = dot (component p f j) C :=
  dot_map _ _ _
end Info
