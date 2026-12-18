import Information.ScaleRegion

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Shortfall

variable {I Y S U Z : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype U] [Fintype Z]
  [Nonempty I] [Nonempty S] [Nonempty U] {A : Channel I Y} {t ε : ℝ}

/-- M019–M020 with a common residual, a common joint law, and the same minimizer. -/
theorem joint_witness (B : Channel S Z) (d : Z → U)
    (ht : 0 ≤ t) (he : 0 ≤ ε) {q : S × U → ℝ} (hq : q ∈ region A S U t ε)
    (hm : IsMinOn (cost (entries (groupOut B d))) (region A S U t ε) q)
    (h : residual (entries (groupOut B d)) q ≠ 0) :
    let w := entries (groupOut B d)
    let F := residual w q
    let P := normalized w q h
    (∀ j, P.p j = F j / (∑ i, F i)) ∧
    IsGreatest (pairing P.p '' region A S U t ε) (pairing P.p q) ∧
    t * H A (joint P) + ε * N (joint P) = pairing P.p q ∧
    pairing P.p q < pairing P.p w ∧ pairing P.p w ≤ H B (joint P) ∧
    pairing P.p (w-q) = (∑ j, F j ^ 2) / (∑ j, F j) ∧
    0 < pairing P.p (w-q) ∧ ε < guessGap t A B P := by
  intro w F P
  have hs := normalized_supporting (geometry A S U t ε).2.2 hq hm h
  have e : t * H A (joint P) + ε * N (joint P) = pairing P.p q :=
    (support_max A P.p ht he).unique hs
  obtain ⟨gap,positive⟩ := normalized_gap h
  have lt : pairing P.p q < pairing P.p w := sub_pos.mp ((pairing_sub P.p q w) ▸ positive)
  have ub : pairing P.p w ≤ H B (joint P) :=
    (pair_entries P.p (groupOut B d)).le.trans (through (joint P) (group_sim B d))
  refine ⟨fun _ => rfl,hs,e,lt,ub,gap,positive,?_⟩
  apply (lt_div_iff₀ (prior_pos P)).mpr
  apply lt_of_lt_of_le _ (le_max_left _ _)
  linarith

/-- If ε bounds all normalized guessing gaps, the residual at every
    minimizer for each fixed decoder vanishes. -/
theorem vanishing (B : Channel S Z) (d : Z → U)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (bound : ∀ P : Law (S × U), guessGap t A B P ≤ ε)
    {q : S × U → ℝ} (hq : q ∈ region A S U t ε)
    (hm : IsMinOn (cost (entries (groupOut B d))) (region A S U t ε) q) :
    residual (entries (groupOut B d)) q = 0 := by
  by_contra h
  obtain ⟨_,_,_,_,_,_,_,gt⟩ := joint_witness B d ht he hq hm h
  exact (not_le.mpr gt) (bound _)

theorem grouped_cover (B : Channel S Z) (d : Z → U)
    (ht : 0 ≤ t) (he : 0 ≤ ε) (bound : ∀ P : Law (S × U), guessGap t A B P ≤ ε) :
    ∃ C D : Channel S U, Sim A C ∧
      ∀ s u, (groupOut B d s).p u ≤ t * (C s).p u + ε * (D s).p u := by
  obtain ⟨q,hq,hm⟩ := region_min A (groupOut B d) t ε
  have h := residual_zero.mp (vanishing B d ht he bound hq hm)
  obtain ⟨C,D,hc,rfl⟩ := (region_iff _).mp hq
  exact ⟨C,D,hc,fun s u => h (s,u)⟩

theorem guess_bound_iff (A : Channel I Y) (B : Channel S Z) (U : Type)
    [Fintype U] [Nonempty U] (ht : 0 ≤ t) (he : 0 ≤ ε) :
    restricted U t A B ≤ ε ↔ ∀ P : Law (S × U), guessGap t A B P ≤ ε := by
  constructor
  · exact fun h P => (guess_upper t ht A B P le_rfl).trans h
  intro bound
  refine peak_le _ fun d => ?_
  obtain ⟨C,D,hc,h⟩ := grouped_cover B d ht he bound
  exact ((loss_game t A _).2.1 C hc).trans ((dominate_iff _ _ _ _ he).mpr ⟨D,h⟩)

/-- The same minimizer separates arbitrary nonnegative reward matrices
    in the fixed-target formulation, before normalization. -/
theorem separating_matrix (W : Channel S U) (ht : 0 ≤ t) (he : 0 ≤ ε)
    {q : S × U → ℝ} (hq : q ∈ region A S U t ε)
    (hm : IsMinOn (cost (entries W)) (region A S U t ε) q)
    (h : residual (entries W) q ≠ 0) :
    let F := fun s u => residual (entries W) q (s,u)
    (∀ s u, 0 ≤ F s u) ∧ t * H A F + ε * N F < dot F W := by
  intro F
  refine ⟨fun _ _ => le_max_right _ _,?_⟩
  have hh := supporting (geometry A S U t ε).2.2 hq hm
  have e : t * H A F + ε * N F = pairing (residual (entries W) q) q :=
    (support_max A _ ht he).unique hh
  rw [e]
  have hlt := (residual_gap h).2
  rw [← (residual_gap h).1,pairing_sub,pair_entries] at hlt
  exact sub_pos.mp hlt

theorem finite_duality (A : Channel I Y) (W : Channel S U) (ht : 0 ≤ t) (he : 0 ≤ ε) :
    (∃ q ∈ region A S U t ε, entries W ≤ q) ↔
      ∀ F : S → U → ℝ, (∀ s u, 0 ≤ F s u) → dot F W ≤ t * H A F + ε * N F := by
  constructor
  · rintro ⟨q,hq,hw⟩ F hf
    let p : S × U → ℝ := fun j => F j.1 j.2
    have hh : dot F W = pairing p (entries W) := (pair_entries p W).symm
    rw [hh]
    exact le_trans (b := pairing p q)
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (hf _ _))
      ((support_max A p ht he).2 (Set.mem_image_of_mem _ hq))
  intro h
  obtain ⟨q,hq,hm⟩ := region_min A W t ε
  refine ⟨q,hq,residual_zero.mp ?_⟩
  by_contra ne
  obtain ⟨hf,hg⟩ := separating_matrix W ht he hq hm ne
  exact (not_lt.mpr (h _ hf)) hg

end Info.Scale.Shortfall
