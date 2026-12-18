import Information.Unrestricted
import Mathlib.Data.Fintype.Perm

noncomputable section
open Finset
open scoped Classical
namespace Info

variable {I Y S Z G : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Group G] [Fintype G]

def uniform (G : Type) [Fintype G] [Nonempty G] : Law G where
  p _ := (Fintype.card G : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

structure Symmetry (B : Channel S Z) (G : Type) [Group G] where
  row : G → Equiv.Perm S
  col : G → Equiv.Perm Z
  rows : ∀ g h s, row (g*h) s = row g (row h s)
  cols : ∀ g h z, col (g*h) z = col g (col h z)
  preserve : ∀ g s z, (B (row g s)).p (col g z) = (B s).p z
  orbit : ∀ s z s' z', 0 < (B s).p z → 0 < (B s').p z' →
    ∃ g, row g s = s' ∧ col g z = z'

namespace Symmetry
variable {B : Channel S Z} (σ : Symmetry B G)

def rotate (C : Channel S Z) (g : G) : Channel S Z :=
  fun s => (C (σ.row g s)).map (σ.col g).symm

theorem rotate_p (C : Channel S Z) (g : G) (s : S) (z : Z) :
    (σ.rotate C g s).p z = (C (σ.row g s)).p (σ.col g z) := by
  simp [rotate,Law.map,Equiv.symm_apply_eq]

def sym (C : Channel S Z) := combine (uniform G) (σ.rotate C)

theorem sim_sym (C : Channel S Z) : Sim C (σ.sym C) :=
  ⟨G,inferInstance,uniform G,(fun g s => σ.row g s),fun g z => (σ.col g).symm z,fun _ _ => rfl⟩

theorem invariant (C : Channel S Z) (h : G) (s : S) (z : Z) :
    (σ.sym C (σ.row h s)).p (σ.col h z) = (σ.sym C s).p z := by
  simp only [sym,combine,rotate_p,← σ.rows,← σ.cols,uniform]
  exact Equiv.sum_comp (Equiv.mulRight h)
    (fun g => (Fintype.card G : ℝ)⁻¹ * (C (σ.row g s)).p (σ.col g z))

variable [Nonempty S]

def supportReward (B : Channel S Z) (s : S) (z : Z) :=
  if 0 < (B s).p z then (uniform S).p s else 0

theorem dot_rotate (C : Channel S Z) (g : G) :
    dot (supportReward B) (σ.rotate C g) = dot (supportReward B) C := by
  unfold dot
  conv_rhs => rw [← Equiv.sum_comp (σ.row g)]
  apply sum_congr rfl
  intro s _
  conv_rhs => rw [← Equiv.sum_comp (σ.col g)]
  simp only [supportReward,uniform,rotate_p,σ.preserve]

theorem dot_sym (C : Channel S Z) :
    dot (supportReward B) (σ.sym C) = dot (supportReward B) C := by
  rw [sym,mixed_dot]
  simp only [dot_rotate,← sum_mul,Law.total,one_mul]

theorem ratio (C : Channel S Z) :
    ∀ s z, 0 < (B s).p z →
    (σ.sym C s).p z = dot (supportReward B) C * (B s).p z := by
  intro s z h
  let r := (σ.sym C s).p z / (B s).p z
  have hr (x : S) (u : Z) (hu : 0 < (B x).p u) :
      (σ.sym C x).p u = r * (B x).p u := by
    obtain ⟨g,rfl,rfl⟩ := σ.orbit _ _ _ _ h hu
    rw [σ.invariant,σ.preserve]
    exact (div_mul_cancel₀ _ h.ne').symm
  have he : dot (supportReward B) C = r := by
    rw [← σ.dot_sym]
    calc
      _ = ∑ x, (uniform S).p x * r := by
        refine sum_congr rfl fun x _ => ?_
        conv_rhs => rw [← mul_one ((uniform S).p x * r),← (B x).total,mul_sum]
        apply sum_congr rfl
        intro u _
        unfold supportReward
        split
        · next hu => rw [hr _ _ hu,mul_assoc]
        · next hu => rw [le_antisymm (le_of_not_gt hu) ((B x).nonneg u),mul_zero,zero_mul]
      _ = _ := by rw [← sum_mul,Law.total,one_mul]
  rw [he]
  exact hr s z h

theorem reward_norm (B : Channel S Z) [Nonempty Z] : N (supportReward B) ≤ 1 := by
  rw [← (uniform S).total]
  refine sum_le_sum fun s _ => peak_le _ fun z => ?_
  unfold supportReward
  split
  · exact le_rfl
  · exact (uniform S).nonneg _

theorem self_score (B : Channel S Z) : dot (supportReward B) B = 1 := by
  rw [← (uniform S).total]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← mul_one ((uniform S).p s),← (B s).total,mul_sum]
  apply sum_congr rfl
  intro z _
  unfold supportReward
  split
  · rfl
  · next h => rw [le_antisymm (le_of_not_gt h) ((B s).nonneg z),mul_zero,mul_zero]

include σ in
theorem orbit_overlap [Nonempty I] [Nonempty Z] (A : Channel I Y) (t : ℝ) (ht : 0 < t) :
    overlap t A B = min 1 (t * H A (supportReward B)) := by
  let h := H A (supportReward B)
  have ub : 1 - t*h ≤ loss t A B := by
    have l := (dual t ht.le A B).2 (show dot (supportReward B) B - t*h ∈ _
      from ⟨supportReward B,fun s z => by
        unfold supportReward; split; exact (uniform S).nonneg _; exact le_rfl,reward_norm B,rfl⟩)
    rw [self_score] at l
    exact l
  apply le_antisymm
  · have hl := loss_nonneg t A B
    unfold loss at hl ub
    exact le_min (by linarith) (by change _ ≤ t*h; linarith)
  · obtain ⟨C,hc,he⟩ := H_attain A (supportReward B)
    have hh := (loss_game t A B).2.1 _ (sim_trans hc (σ.sim_sym C))
    have hmin (s : S) : common t (B s) (σ.sym C s) = min 1 (t*h) := by
      calc
        _ = ∑ z, min 1 (t*h) * (B s).p z := by
          refine sum_congr rfl fun z _ => ?_
          rcases ((B s).nonneg z).eq_or_lt with hz|hz
          · rw [← hz,mul_zero,min_eq_left (mul_nonneg ht.le ((σ.sym C s).nonneg z))]
          · rw [σ.ratio C s z hz,← he,← mul_assoc]
            change min _ (t*h * _) = _
            rcases le_total 1 (t*h) with hl|hl
            · rw [min_eq_left hl,min_eq_left (le_mul_of_one_le_left hz.le hl),one_mul]
            · rw [min_eq_right hl,min_eq_right (mul_le_of_le_one_left hz.le hl)]
        _ = _ := by rw [← mul_sum,Law.total,mul_one]
    have hw : worst t B (σ.sym C) ≤ 1 - min 1 (t*h) := by
      apply peak_le
      rintro ⟨s,E⟩
      rw [← hmin s]
      exact (short_max t (B s) (σ.sym C s)).2 (Set.mem_range_self E)
    unfold loss at hh
    change min 1 (t*h) ≤ _
    linarith
end Symmetry
end Info
