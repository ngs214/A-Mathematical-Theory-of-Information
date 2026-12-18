import Information.TablesConverse
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables

structure RegularFaces {X Z : Type} (S : Z → Set X) (d : ℕ) where
  core : Set X
  faces : Finset (Finset X)
  hasFace : faces.Nonempty
  large : 2 ≤ d
  connected : Connected (touch S) core
  size : ∀ F ∈ faces, F.card = d
  degree : ∀ x ∈ core, (faces.filter (fun F => x ∈ F)).card = d
  occurs : ∀ F ∈ faces, ∃ i, core ∩ S i = (F : Set X)
  maximal : ∀ F ∈ faces, ∀ i, (F : Set X) ⊆ core ∩ S i → core ∩ S i = (F : Set X)

end Info.Tables
