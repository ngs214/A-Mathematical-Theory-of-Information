import Information.FirstInterval
import Information.Complete

noncomputable section
open Filter Topology
namespace Info.Block
open Scale

theorem domain_measure (D : Domain) {A : SeriesChan}
    (hA : A ∈ D.members) (h : FirstEquiv A (ref 1))
    (g : D.Obj → ℝ) (hg : D.rulers.Cal g) : g ⟨A,hA⟩ = 1 := by
  let r : Domain.Scalar := ⟨1,zero_le_one⟩
  have he : g (D.basic r) = 1 := hg.2 r
  exact (le_antisymm
    (hg.1 (show (⟨A,hA⟩:D.Obj) ≤ D.basic r from h.2))
    (hg.1 (show D.basic r ≤ (⟨A,hA⟩:D.Obj) from h.1))).trans he

theorem interval_domain (h : ℕ → ℕ) (hd : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => (h n : ℝ)/n) atTop (𝓝 0))
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : ℕ → ℕ+, (∀ n, 2^n ≤ (M n).val * 2^(h n) ∧ (M n).val ≤ 2^(n+h n)) ∧
      Tendsto (fun n => S n (M n).val) atTop (𝓝 α) ∧
      FirstEquiv (links M) (ref 1) ∧ FirstEquiv (links M) channel ∧
      ∀ (D : Domain) (g : D.Obj → ℝ), D.rulers.Cal g →
        (∀ hl : links M ∈ D.members, g ⟨links M,hl⟩ = 1) ∧
        (∀ hc : channel ∈ D.members, g ⟨channel,hc⟩ = 1) := by
  obtain ⟨M,hb,ht,he,hc,_⟩ := interval_and_rate h hd hs α ha
  refine ⟨M,hb,ht,he,hc,fun D g hg => ⟨fun hl => domain_measure D hl he g hg,?_⟩⟩
  exact fun hk => domain_measure D hk ⟨hc.2.trans he.1,he.2.trans hc.1⟩ g hg

end Info.Block
