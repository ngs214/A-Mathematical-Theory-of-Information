import Information.AggLayered
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank

def fair_ratios : Set ℝ :=
  {v | ∃ (I : Type) (_ : Fintype I) (p : Law I), avgRank (p.pair fair) / avgRank p = v}

theorem fair_supremum : IsLUB fair_ratios 2 ∧ 2 ∉ fair_ratios := by
  have h (v : ℝ) (hv : v ∈ fair_ratios) : v < 2 := by
    obtain ⟨I,inst,p,rfl⟩ := hv
    rw [fair_ratio]
    have hp : 0 < avgRank p := p.mean_pos ((sort p.mass).pos)
    exact sub_lt_self _ (by positivity)
  refine ⟨⟨fun v hv => (h v hv).le,?_⟩,fun e => (h 2 e).false⟩
  intro v hv
  apply le_of_tendsto fair_limit
  exact Eventually.of_forall (fun n => hv ⟨Fin (n+1),inferInstance,full _,rfl⟩)

variable {Y : Type} [Fintype Y] {F : Y → Type} [∀ y, Fintype (F y)]

def supportMax (F : Y → Type) [∀ y, Fintype (F y)] :=
  univ.sup (fun y => Fintype.card (F y))

theorem supportMax_spec (P : Law Y) (A : ∀ y, Law (F y)) :
    (∀ y, Fintype.card (F y) ≤ supportMax F) ∧
      (∃ y, Fintype.card (F y) = supportMax F) ∧ 0 < supportMax F := by
  haveI := P.nonempty
  have hu : ∀ y, Fintype.card (F y) ≤ supportMax F :=
    fun y => le_sup (f := fun y => Fintype.card (F y)) (mem_univ y)
  obtain ⟨y,_,k⟩ := exists_max_image univ (fun y => Fintype.card (F y)) univ_nonempty
  exact ⟨hu,⟨y,le_antisymm (hu y) (Finset.sup_le k)⟩,
    (Fintype.card_pos_iff.mpr (A y).nonempty).trans_le (hu y)⟩

theorem orders_uniform {M : ℕ} (hm : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Y : Type) (_ : Fintype Y) (F : Y → Type) (_ : ∀ y, Fintype (F y))
      (P : Law Y) (A : ∀ y, Law (F y)), supportMax F ≤ M → ∀ r : ℝ,
        |increment P A (extremizer (Nat.succ_pos n) r) r - U P A r| < ε := by
  filter_upwards [(log_ratio_lim hm).eventually (gt_mem_nhds he)] with n hn
  intro Y iY F iF P A hM r
  have hu : ∀ y, Fintype.card (F y) ≤ M :=
    fun y => ((supportMax_spec P A).1 y).trans hM
  obtain ⟨hk,hh⟩ := all_order_bound P A (Nat.succ_pos n) r hu
  have e : U P A r = target P A r := all_order_sup _ _ _
  rw [e,abs_sub_comm,abs_of_nonneg hk]
  exact hh.trans_lt hn

end Info.Rank
