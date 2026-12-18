import Information.Operational
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z X U V : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Fintype X] [Fintype U] [Fintype V] [Nonempty S] [Nonempty I] [Nonempty X]
  [Nonempty U] [Nonempty V] [Nonempty Z]

theorem worst_tv (B C : Channel S Z) : worst 1 B C = peak (fun s => TV (B s) (C s)) := by
  apply le_antisymm
  · apply peak_le
    rintro ⟨s,E⟩
    apply le_trans _ (le_peak _ s)
    rw [tv_common]
    exact (short_max _ _ _).2 (Set.mem_range_self E)
  · apply peak_le
    intro s
    rw [tv_common]
    obtain ⟨E,h⟩ := (short_max 1 (B s) (C s)).1
    exact h.ge.trans (le_peak (test 1 B C) (s,E))

theorem zero_worst (B C : Channel S Z) : worst 1 B C = 0 ↔ B = C := by
  constructor
  · intro h
    funext s
    have he : (B s).p = (C s).p := by
      funext z
      have ht := le_peak (fun x => TV (B x) (C x)) s
      rw [← worst_tv,h] at ht
      rw [tv_common] at ht
      have hg := (short_max 1 (B s) (C s)).2 (Set.mem_range_self {z})
      have hk := (short_max 1 (C s) (B s)).2 (Set.mem_range_self {z})
      rw [show common 1 (C s) (B s) = common 1 (B s) (C s) by simp [common,min_comm]] at hk
      simp [short,Law.mass] at hg hk
      linarith
    exact (by
      generalize B s = p, C s = q at *
      cases p; cases q; simp_all)
  · rintro rfl
    rw [worst_tv]
    obtain ⟨s,hs⟩ := at_peak (fun s => TV (B s) (B s))
    rw [hs,tv_common]
    simp [common,Law.total]

theorem loss_zero (A : Channel I Y) (B : Channel S Z) :
    loss 1 A B = 0 ↔ Sim A B := by
  constructor
  · intro h
    obtain ⟨C,hc,he⟩ := (loss_game 1 A B).1
    rw [(zero_worst B C).mp (he.trans h)]
    exact hc
  · intro h
    exact le_antisymm (((loss_game 1 A B).2.1 B h).trans_eq ((zero_worst B B).mpr rfl))
      (loss_nonneg _ _ _)

theorem full_upper (t : ℝ) (ht : 0 ≤ t) (A : Channel I Y) (B : Channel S Z)
    (F : X → U → ℝ) (hF : ∀ x u, 0 ≤ F x u) :
    H B F - t * H A F ≤ N F * loss t A B := by
  obtain ⟨⟨e,d⟩,he⟩ := at_peak (fun r : Rule S Z X U => dot F (play B r))
  have hh : H B F = dot F (fun s => (B (e s)).map d) := he
  rw [hh]
  exact upper_by A t ht F hF e d B

theorem unrestricted (A : Channel I Y) (B : Channel S Z) :
    IsLeast {v | ∃ C : Channel S Z, Sim A C ∧ v = peak (fun s => TV (B s) (C s))}
      (loss 1 A B) ∧
    (∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty X] [Nonempty U],
      (∀ D : Task X U, H B D.matrix - H A D.matrix ≤ loss 1 A B) ∧
      (∀ p : Law (X × U), (H B (joint p) - H A (joint p)) / N (joint p) ≤ loss 1 A B)) ∧
    (∃ D : Task S Z, H B D.matrix - H A D.matrix = loss 1 A B) ∧
    (∃ p : Law (S × Z), (H B (joint p) - H A (joint p)) / N (joint p) = loss 1 A B) := by
  obtain ⟨C,hc,hv⟩ := (loss_game 1 A B).1
  refine ⟨⟨⟨C,hc,hv.symm.trans (worst_tv _ _)⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨W,hw,rfl⟩
    rw [← worst_tv]
    exact (loss_game 1 A B).2.1 W hw
  · intro X U fX fU nX nU
    constructor
    · intro D
      simpa using (full_upper 1 zero_le_one A B _ D.nonneg).trans
        (mul_le_of_le_one_left (loss_nonneg 1 A B) D.norm)
    · intro p
      apply (div_le_iff₀ (prior_pos p)).mpr
      rw [mul_comm (loss 1 A B)]
      simpa using full_upper 1 zero_le_one A B (joint p) (fun _ _ => p.nonneg _)
  · rw [← restrict_full 1 zero_le_one A B (le_refl (Fintype.card Z))]
    exact ⟨by simpa using (operational Z 1 one_pos A B).2.1,(unit_price Z A B).2⟩

theorem task_order (A : Channel I Y) (B : Channel S Z) :
    Sim A B ↔ ∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty X] [Nonempty U],
      ∀ F : X → U → ℝ, (∀ x u, 0 ≤ F x u) → H B F ≤ H A F := by
  constructor
  · intro h X U fX fU nX nU F _
    obtain ⟨C,hc,he⟩ := H_attain B F
    exact he.le.trans (through _ (sim_trans h hc))
  · intro h
    obtain ⟨D,hd⟩ := (unrestricted A B).2.2.1
    apply (loss_zero A B).mp
    exact le_antisymm (hd.ge.trans (sub_nonpos.mpr (h _ _ _ D.nonneg))) (loss_nonneg _ _ _)

theorem compose_price {J K : Type} [Fintype J] [Fintype K] [Nonempty J]
    (V : Type) [Fintype V] [Nonempty V] (A : Channel I Y) (B : Channel S Z) (C : Channel J K)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    restricted V (s*t) A C ≤ restricted V s B C + s * restricted V t A B := by
  obtain ⟨D,hD⟩ := restrict_witness V (s*t) A C
  apply hD.trans
  have h₁ := decision_upper s hs.le B C D (le_refl (Fintype.card V))
  have h₂ := decision_upper t ht.le A B D (le_refl (Fintype.card V))
  linarith [mul_le_mul_of_nonneg_left h₂ hs.le]
end Info
