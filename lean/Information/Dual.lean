import Information.Decision

noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z X U V : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Fintype X] [Fintype U] [Fintype V]

structure Task (X U : Type) [Fintype X] where
  prior : Law X
  reward : X → U → ℝ
  bound : ∀ x u, reward x u ∈ Set.Icc (0:ℝ) 1

def Task.matrix (D : Task X U) (x : X) (u : U) := D.prior.p x * D.reward x u

theorem Task.nonneg (D : Task X U) (x : X) (u : U) : 0 ≤ D.matrix x u :=
  mul_nonneg (D.prior.nonneg x) (D.bound x u).1

theorem Task.norm [Nonempty U] (D : Task X U) : N D.matrix ≤ 1 := by
  rw [← D.prior.total]
  exact sum_le_sum fun x _ => peak_le _ fun u =>
    mul_le_of_le_one_right (D.prior.nonneg x) (D.bound x u).2

def eventTask (q : Law (S × Finset U)) : Task S U :=
  let w (s : S) := ∑ E, q.p (s,E)
  let F (s : S) (u : U) := ∑ E, if u ∈ E then q.p (s,E) else 0
  { prior := ⟨w,fun _ => sum_nonneg fun _ _ => q.nonneg _,
      by simpa [Fintype.sum_prod_type,w] using q.total⟩
    reward := fun s u => F s u / w s
    bound := by
      intro s u
      have hw : 0 ≤ w s := sum_nonneg fun _ _ => q.nonneg _
      have hl : 0 ≤ F s u := sum_nonneg fun _ _ => by split <;> simp [q.nonneg]
      have hu : F s u ≤ w s := sum_le_sum fun _ _ => by split <;> simp [q.nonneg]
      exact ⟨div_nonneg hl hw, div_le_one_of_le₀ hu hw⟩ }

theorem event_entry (q : Law (S × Finset U)) (s : S) (u : U) :
    (eventTask q).matrix s u = ∑ E, if u ∈ E then q.p (s,E) else 0 := by
  simp only [Task.matrix,eventTask]
  by_cases hw : (∑ E, q.p (s,E)) = 0
  · have he : ∀ E, q.p (s,E) = 0 := fun E => le_antisymm
      ((single_le_sum (f := fun E => q.p (s,E)) (fun i _ => q.nonneg _) (mem_univ E)).trans_eq hw)
      (q.nonneg _)
    simp [he]
  · exact mul_div_cancel₀ _ hw

theorem event_dot (q : Law (S × Finset U)) (C : Channel S U) :
    dot (eventTask q).matrix C = ∑ j, q.p j * (C j.1).mass j.2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp only [event_entry,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,Law.mass,mul_sum]

variable [Nonempty S] [Nonempty I] [Nonempty U]
theorem dual_witness (t : ℝ) (A : Channel I Y) (W : Channel S U) :
    ∃ D : Task S U, loss t A W ≤ dot D.matrix W - t * H A D.matrix := by
  obtain ⟨q,hq⟩ := (loss_game t A W).2.2
  let D := eventTask q
  obtain ⟨r,hr⟩ := at_peak (fun r : Rule I Y S U => dot D.matrix (play A r))
  refine ⟨D,(hq r).trans_eq ?_⟩
  change _ = dot D.matrix W - t * peak (fun r : Rule I Y S U => dot D.matrix (play A r))
  rw [hr]
  simp only [D,event_dot,test,short,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem dual (t : ℝ) (ht : 0 ≤ t) (A : Channel I Y) (W : Channel S U) :
    IsGreatest {v : ℝ | ∃ F : S → U → ℝ, (∀ s u, 0 ≤ F s u) ∧ N F ≤ 1 ∧
      v = dot F W - t * H A F} (loss t A W) := by
  have ub (F : S → U → ℝ) (h : ∀ s u, 0 ≤ F s u) (hn : N F ≤ 1) :
      dot F W - t * H A F ≤ loss t A W := by
    have hs := upper_by A t ht F h id id W
    rw [dot_map] at hs
    exact hs.trans (mul_le_of_le_one_left (loss_nonneg t A W) hn)
  constructor
  · obtain ⟨D,hD⟩ := dual_witness t A W
    exact ⟨D.matrix,D.nonneg,D.norm,le_antisymm hD (ub _ D.nonneg D.norm)⟩
  · rintro _ ⟨F,h,hn,rfl⟩
    exact ub F h hn

variable [Nonempty V]

theorem restrict_nn (V : Type) [Fintype V] [Nonempty V] (t : ℝ)
    (A : Channel I Y) (B : Channel S Z) : 0 ≤ restricted V t A B := by
  let d : Z → V := fun _ => Classical.arbitrary V
  exact (loss_nonneg t A (groupOut B d)).trans
    (le_peak (fun g : Z → V => loss t A (groupOut B g)) d)

theorem restrict_witness (V : Type) [Fintype V] [Nonempty V] (t : ℝ)
    (A : Channel I Y) (B : Channel S Z) :
    ∃ D : Task S V, restricted V t A B ≤ H B D.matrix - t * H A D.matrix := by
  obtain ⟨d,hd⟩ := at_peak (fun g : Z → V => loss t A (groupOut B g))
  obtain ⟨D,hD⟩ := dual_witness t A (groupOut B d)
  have he : dot D.matrix (groupOut B d) ≤ H B D.matrix :=
    through _ (sim_pure id d (fun _ _ => rfl))
  exact ⟨D,hd.le.trans (hD.trans (sub_le_sub he (le_refl _)))⟩

theorem restrict_full [Nonempty Z] (t : ℝ) (ht : 0 ≤ t) (A : Channel I Y)
    (B : Channel S Z) (hk : Fintype.card Z ≤ Fintype.card V) :
    restricted V t A B = loss t A B := by
  apply le_antisymm
  · obtain ⟨D,hD⟩ := restrict_witness V t A B
    obtain ⟨⟨e,d⟩,he⟩ := at_peak (fun r : Rule S Z S V => dot D.matrix (play B r))
    have hh : H B D.matrix = dot D.matrix (fun s => (B (e s)).map d) := he
    rw [hh] at hD
    exact hD.trans ((upper_by A t ht _ D.nonneg e d B).trans
      (mul_le_of_le_one_left (loss_nonneg t A B) D.norm))
  · obtain ⟨D,hD⟩ := dual_witness t A B
    have hb : dot D.matrix B ≤ H B D.matrix := through _ (sim_refl B)
    exact hD.trans ((sub_le_sub hb (le_refl _)).trans
      ((restricted_upper A B t ht _ D.nonneg hk).trans
        (mul_le_of_le_one_left (restrict_nn V t A B) D.norm)))
end Info
