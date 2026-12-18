import Information.ScaleExact
import Information.ScaleWindow

/-! Cross-checks on the literal channel chosen for noiseless products
    and the empty decision-state case of the window bound. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

theorem tag_product_eq (A : Chan) (n : ℕ+) : tag A n = times A (J n) := by
  have he : (tag A n).W = (times A (J n)).W := by
    funext x
    have h : ((tag A n).W x).p = ((times A (J n)).W x).p :=
      funext fun y => tag_law A n x.1 x.2 y.1 y.2
    generalize (tag A n).W x = u at *
    generalize (times A (J n)).W x = v at *
    cases u
    cases v
    congr
  unfold tag times J
  congr 1

theorem untagged_closed (S : Set Chan) : UnboundedTags S ↔
    ∀ A ∈ S, ∀ k : ℕ, ∃ n : ℕ+, k ≤ n.val ∧ times A (J n) ∈ S := by
  simp only [UnboundedTags,tag_product_eq]

theorem window_values_all {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
    (A : Chan) (k l : ℕ) (F : X → U → ℝ) (hf : ∀ x u, 0 ≤ F x u) (hn : N F ≤ 1) :
    value (J (powTwo k)) F - prob A {i | i < k} ≤ value A F ∧
    value A F ≤ value (J (powTwo l)) F + prob A {i | l < i} := by
  cases isEmpty_or_nonempty X with
  | inr h => exact window_values A k l F hf hn
  | inl h =>
    have hz (B : Chan) : value B F = 0 := by
      obtain ⟨e,d,he⟩ := achieve B F
      simp [he,gain]
    have hp (E : Set ℕ) : 0 ≤ prob A E := tsum_nonneg (fun i => by
      split;exact mass_nonneg A i;exact le_rfl)
    simp only [hz,zero_sub,zero_add,neg_nonpos,hp,and_self]

end Info.Scale
