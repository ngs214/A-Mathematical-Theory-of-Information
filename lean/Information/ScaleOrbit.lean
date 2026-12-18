import Information.Orbit

noncomputable section
open Finset
open scoped Classical
namespace Info.Symmetry

variable {I Y S Z G : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Group G] [Fintype G] {B : Channel S Z} (σ : Symmetry B G)

def trim (B : Channel S Z) (F : S → Z → ℝ) (s : S) (z : Z) :=
  if 0 < (B s).p z then F s z else 0

theorem trim_dot (F : S → Z → ℝ) : dot (trim B F) B = dot F B := by
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro z _
  unfold trim
  split
  · rfl
  next hz => rw [le_antisymm (le_of_not_gt hz) ((B s).nonneg z),mul_zero,mul_zero]

def average (F : S → Z → ℝ) (s : S) (z : Z) :=
  ∑ g, (uniform G).p g * F ((σ.row g).symm s) ((σ.col g).symm z)

theorem avg_dot (F : S → Z → ℝ) (C : Channel S Z) :
    dot (σ.average F) C = dot F (σ.sym C) := by
  have he (g : G) :
      dot F (σ.rotate C g) = ∑ s, ∑ z, F ((σ.row g).symm s) ((σ.col g).symm z) * (C s).p z := by
    conv_rhs => rw [← Equiv.sum_comp (σ.row g)]
    apply sum_congr rfl
    intro s _
    conv_rhs => rw [← Equiv.sum_comp (σ.col g)]
    simp only [rotate_p,Equiv.symm_apply_apply]
  rw [sym,mixed_dot]
  simp only [he]
  simp only [dot,average,mul_sum,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]

theorem avg_target (F : S → Z → ℝ) : dot (σ.average F) B = dot F B := by
  rw [avg_dot,sym,mixed_dot]
  have he (g : G) : dot F (σ.rotate B g) = dot F B := by
    simp only [dot,rotate_p,σ.preserve]
  simp only [he,← sum_mul,Law.total,one_mul]

omit [Fintype S] in
theorem avg_invariant (F : S → Z → ℝ) (h : G) (s : S) (z : Z) :
    σ.average F (σ.row h s) (σ.col h z) = σ.average F s z := by
  unfold average
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  apply sum_congr rfl
  intro g _
  have hs : (σ.row (h*g)).symm (σ.row h s) = (σ.row g).symm s :=
    (Equiv.symm_apply_eq _).mpr (by rw [σ.rows,Equiv.apply_symm_apply])
  have hz : (σ.col (h*g)).symm (σ.col h z) = (σ.col g).symm z :=
    (Equiv.symm_apply_eq _).mpr (by rw [σ.cols,Equiv.apply_symm_apply])
  simp only [show Equiv.mulLeft h g = h*g from rfl,uniform,hs,hz]

variable [Nonempty I] [Nonempty Z]

def mixture {R : Type} [Fintype R] (p : Law R) (F : R → S → Z → ℝ) (s : S) (z : Z) :=
  ∑ r, p.p r * F r s z

theorem H_convex {R : Type} [Fintype R] (p : Law R) (F : R → S → Z → ℝ)
    (A : Channel I Y) : H A (mixture p F) ≤ ∑ r, p.p r * H A (F r) := by
  obtain ⟨C,hc,he⟩ := H_attain A (mixture p F)
  rw [he]
  refine le_trans (b := ∑ r, p.p r * dot (F r) C) ?_ (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (through _ hc) (p.nonneg _))
  apply le_of_eq
  simp only [dot,mixture,sum_mul,mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]

theorem trim_cost (A : Channel I Y) {F : S → Z → ℝ} (hf : ∀ s z, 0 ≤ F s z) :
    H A (trim B F) ≤ H A F := by
  obtain ⟨C,hc,he⟩ := H_attain A (trim B F)
  rw [he]
  apply le_trans _ (through F hc)
  refine sum_le_sum fun s _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ ((C s).nonneg z)
  unfold trim
  split
  · exact le_rfl
  exact hf _ _

theorem permute_le (A : Channel I Y) (F : S → Z → ℝ) (r : Equiv.Perm S) (c : Equiv.Perm Z) :
    H A (fun s z => F (r s) (c z)) ≤ H A F := by
  obtain ⟨C,hc,he⟩ := H_attain A (fun s z => F (r s) (c z))
  let D := fun s => (C (r.symm s)).map c
  have hd : Sim C D := sim_pure r.symm c (fun _ _ => rfl)
  rw [he]
  apply le_trans _ (through F (sim_trans hc hd))
  apply le_of_eq
  unfold D
  rw [dot_map,dot,dot]
  conv_rhs => rw [← Equiv.sum_comp r]
  simp

theorem permute_cost (A : Channel I Y) (F : S → Z → ℝ) (r : Equiv.Perm S) (c : Equiv.Perm Z) :
    H A (fun s z => F (r s) (c z)) = H A F := by
  apply le_antisymm (permute_le _ _ _ _)
  simpa using (permute_le A (fun s z => F (r s) (c z)) r.symm c.symm)

theorem avg_cost (A : Channel I Y) (F : S → Z → ℝ) : H A (σ.average F) ≤ H A F := by
  obtain ⟨C,hc,he⟩ := H_attain A (σ.average F)
  rw [he,avg_dot]
  exact through F (sim_trans hc (σ.sim_sym C))

variable [Nonempty S]

theorem N_convex {R : Type} [Fintype R] (p : Law R) (F : R → S → Z → ℝ) :
    N (mixture p F) ≤ ∑ r, p.p r * N (F r) := by
  simpa only [direct] using H_convex p F (idChan S)

theorem norm_bounds {F : S → Z → ℝ} (hf : ∀ s z, 0 ≤ F s z) :
    N (σ.average (trim B F)) ≤ N (trim B F) ∧ N (trim B F) ≤ N F := by
  simp only [← direct]
  exact ⟨σ.avg_cost _ _,trim_cost _ hf⟩

theorem avg_shape {F : S → Z → ℝ} (hf : ∀ s z, 0 ≤ F s z) (hn : N F ≤ 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, σ.average (trim B F) =
      fun s z => u * supportReward B s z := by
  let x := Classical.arbitrary S
  obtain ⟨y,hy⟩ : ∃ y, 0 < (B x).p y := by
    by_contra! h
    have e := sum_nonpos (s:=univ) (fun y _ => h y)
    rw [(B x).total] at e
    exact (not_le.mpr one_pos) e
  let r := σ.average (trim B F) x y
  have hr : 0 ≤ r := sum_nonneg fun g _ => mul_nonneg ((uniform G).nonneg g) (by
    unfold trim
    split
    · exact hf _ _
    exact le_rfl)
  let u := r * (Fintype.card S:ℝ)
  have hu : 0 ≤ u := mul_nonneg hr (by positivity)
  have h (s : S) (z : Z) : σ.average (trim B F) s z = u * supportReward B s z := by
    rw [supportReward]
    split
    · next hz =>
      obtain ⟨g,rfl,rfl⟩ := σ.orbit x y s z hy hz
      rw [avg_invariant]
      change r = r * (Fintype.card S:ℝ) * (Fintype.card S:ℝ)⁻¹
      rw [mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α:=S))),mul_one]
    next hz =>
      rw [mul_zero]
      apply sum_eq_zero
      intro g _
      have he := σ.preserve g ((σ.row g).symm s) ((σ.col g).symm z)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at he
      rw [trim,← he,if_neg hz,mul_zero]
  refine ⟨u,⟨hu,?_⟩,funext fun s => funext (h s)⟩
  have e : dot (σ.average (trim B F)) B = u := by
    simp only [dot,h,mul_assoc,← mul_sum]
    change u * dot (supportReward B) B = u
    rw [self_score,mul_one]
  rw [avg_target,trim_dot] at e
  rw [← e]
  refine le_trans ?_ hn
  exact sum_le_sum fun s _ => by
    simpa only [mul_comm] using (B s).avg_le (F s) (le_peak _)

theorem dual_average (A : Channel I Y) {t : ℝ} (ht : 0 < t) {F : S → Z → ℝ}
    (hf : ∀ s z, 0 ≤ F s z) (hn : N F ≤ 1) (h : loss t A B = dot F B - t * H A F) :
    let M := σ.average (trim B F)
    (∀ s z, 0 ≤ M s z) ∧ N M ≤ 1 ∧
      loss t A B = dot M B - t * H A M ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, M = (fun s z => u * supportReward B s z) ∧
        loss t A B = u * (1 - t * H A (supportReward B)) := by
  intro M
  obtain ⟨u,hu,he⟩ := σ.avg_shape hf hn
  have hm : ∀ s z, 0 ≤ M s z := by
    intro s z
    rw [show M = _ from he]
    apply mul_nonneg hu.1
    unfold supportReward
    split
    · exact (uniform S).nonneg s
    exact le_rfl
  have hM : N M ≤ 1 := (σ.norm_bounds hf).1.trans ((σ.norm_bounds hf).2.trans hn)
  have eq : loss t A B = dot M B - t * H A M := by
    apply le_antisymm _ ((dual t ht.le A B).2 ⟨M,hm,hM,rfl⟩)
    rw [h]
    have e : dot M B = dot F B := (σ.avg_target _).trans (trim_dot F)
    rw [e]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((σ.avg_cost _ _).trans (trim_cost _ hf)) ht.le) _
  refine ⟨hm,hM,eq,u,hu,he,?_⟩
  rw [eq,show M = _ from he,H_scale _ _ _ hu.1]
  have e : dot (fun s z => u * supportReward B s z) B = u := by
    simp only [dot,mul_assoc,← mul_sum]
    change u * dot (supportReward B) B = u
    rw [self_score,mul_one]
  rw [e]
  ring

include σ in
theorem scalar_max (A : Channel I Y) {t : ℝ} (ht : 0 < t) :
    IsGreatest {v | ∃ u ∈ Set.Icc (0:ℝ) 1, v = u * (1 - t * H A (supportReward B))}
      (loss t A B) := by
  obtain ⟨F,hf,hn,h⟩ := (dual t ht.le A B).1
  obtain ⟨_,_,_,u,hu,_,he⟩ := σ.dual_average A ht hf hn h
  refine ⟨⟨u,hu,he⟩,?_⟩
  rintro v ⟨r,hr,rfl⟩
  let M := fun s z => r * supportReward B s z
  have hp : ∀ s z, 0 ≤ M s z := by
    intro s z
    refine mul_nonneg hr.1 ?_
    unfold supportReward
    split
    · exact (uniform S).nonneg _
    exact le_rfl
  have hm : N M ≤ 1 := by
    rw [← direct]
    unfold M
    rw [H_scale _ _ _ hr.1,direct]
    exact (mul_le_of_le_one_left (show 0 ≤ N (supportReward B) from
      sum_nonneg fun s _ => by
        let z := Classical.arbitrary Z
        apply le_trans _ (le_peak _ z)
        unfold supportReward
        split
        · exact (uniform S).nonneg _
        exact le_rfl) hr.2).trans (reward_norm _)
  apply (dual t ht.le A B).2
  refine ⟨M,hp,hm,?_⟩
  have e : dot M B = r := by
    simp only [M,dot,mul_assoc,← mul_sum]
    change r * dot (supportReward B) B = r
    rw [self_score,mul_one]
  rw [e]
  unfold M
  rw [H_scale _ _ _ hr.1]
  ring

end Info.Symmetry
