import Information.TablesTree
namespace Info.Rank
variable {X Y : Type}

def gForest (S : Y → Set X) := ∀ y, ∃ g : X → X, (∀ x ∈ S y, g x = x) ∧
  ∀ z, y ≠ z → ∀ i ∈ S z, ∀ j ∈ S z, g i = g j
end Info.Rank
