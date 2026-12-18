import Information.Simultaneous
import Information.Orbit
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y X J : Type} [Fintype I] [Fintype Y] [Fintype X] [Fintype J]
    [Nonempty I] [Nonempty J] {U : J → Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)]

def guarantees (W : Channel I Y) (p : Law X) (f : ∀ j, X → U j → ℝ) : Set (J → ℝ) :=
  {s | 0 ≤ s ∧ ∃ C : Channel X (∀ j, U j), Sim W C ∧ ∀ j, s j ≤ dot (component p f j) C}

theorem guarantee_geometry (W : Channel I Y) (p : Law X) (f : ∀ j, X → U j → ℝ)
    (hf : ∀ j x u, f j x u ∈ Set.Icc (0:ℝ) 1) :
    (guarantees W p f).Nonempty ∧ IsCompact (guarantees W p f) ∧ Convex ℝ (guarantees W p f) ∧
    ∀ {s t}, s ∈ guarantees W p f → 0 ≤ t → t ≤ s → t ∈ guarantees W p f := by
  have ge : guarantees W p f = {s | 0 ≤ s ∧ ∀ q : Law J, ∑ j, q.p j * s j ≤ H W (weighted p f q)} := by
    ext s
    exact and_congr_right fun _ => simultaneous W p f s
  have hd : guarantees W p f ⊆ Set.Icc 0 1 := by
    rintro s ⟨hs,C,hc,h⟩
    refine ⟨hs,fun j => (h j).trans ?_⟩
    change dot (component p f j) C ≤ 1
    have he : ∀ x, ∑ a, component p f j x a * (C x).p a ≤ p.p x := by
      intro x
      calc
        _ ≤ ∑ a, p.p x * (C x).p a := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (p.nonneg x) (hf _ _ _).2) ((C x).nonneg a)
        _ = p.p x := by rw [← mul_sum,Law.total,mul_one]
    exact (sum_le_sum fun x _ => he x).trans_eq p.total
  refine ⟨?_,isCompact_Icc.of_isClosed_subset ?_ hd,?_,?_⟩
  · obtain ⟨C,hc,_⟩ := H_attain W (weighted p f (uniform J))
    exact ⟨0,le_rfl,C,hc,fun j => sum_nonneg fun x _ => sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (p.nonneg _) (hf j x (a j)).1) ((C x).nonneg a)⟩
  · rw [ge,Set.setOf_and]
    apply (isClosed_le continuous_const continuous_id).inter
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun q => isClosed_le (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply j)) continuous_const
  · rw [ge]
    intro s hs t ht a b ha hb hab
    refine ⟨add_nonneg (smul_nonneg ha hs.1) (smul_nonneg hb ht.1),fun q => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      mul_left_comm (q.p _) a,mul_left_comm (q.p _) b,sum_add_distrib,← mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hs.2 q) ha)
      (mul_le_mul_of_nonneg_left (ht.2 q) hb)).trans
    rw [← add_mul,hab,one_mul]
  · rintro s t ⟨hs,C,hc,h⟩ ht he
    exact ⟨ht,C,hc,fun j => (he _).trans (h j)⟩

theorem max_weighted (W : Channel I Y) (p : Law X) (f : ∀ j, X → U j → ℝ) (q : Law J) :
    IsGreatest {r : ℝ | ∃ C : Channel X (∀ j, U j), Sim W C ∧
      r = ∑ j, q.p j * dot (component p f j) C} (H W (weighted p f q)) := by
  obtain ⟨C,hc,h⟩ := H_attain W (weighted p f q)
  refine ⟨⟨C,hc,h.trans (weighted_dot _ _ _ _)⟩,?_⟩
  rintro _ ⟨D,hd,rfl⟩
  rw [← weighted_dot]
  exact through _ hd
end Info
