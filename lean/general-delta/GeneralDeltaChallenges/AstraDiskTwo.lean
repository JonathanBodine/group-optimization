import GeneralDeltaChallenges.AstraDiskClusters

/-! # Routing the two prescribed points of each assigned edge cluster -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Grid Clusters Set

/-- The vertex of the grid with index n has n steps in each direction.
Group numbers may be padded by empty groups. The separation condition
is the only property needed of the grouping by successive gaps. -/
def TwoPointClusters : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ k : ℕ, 4 ≤ k ∧
    ∀ n : ℕ, 2*k ≤ n → ∀ X : Set (Vertex n), (∀ p ∈ X, Paper.S3.Sparse.deep k p) →
    ∀ g : Vertex n → GroupPair c, Grouped k X g →
    ∀ v e, v ≤ c → e ≤ c → ∀ a b : Fin e → Fin v, PlaneGraph a b →
    ∀ M : Marking c v e, Unique M → ∀ l r : Fin e → Vertex n,
    (∀ j i, M (.inr j) = some i → l j ≠ r j ∧ {p ∈ X | g p = i} = {l j,r j}) →
    ∃ A : Fin v → Set (Vertex n),
      BoxGrid.Separate A ∧
      (∀ i, (A i).Nonempty ∧ BoxGrid.Tied Interior.left Interior.right (A i)) ∧
      (∀ j, BoxGrid.Bridge Interior.left Interior.right (A (a j)) (A (b j))) ∧
      ∀ p ∈ X, ∀ u, p ∈ A u ↔ M (.inl u) = some (g p) ∨
        ∃ j, M (.inr j) = some (g p) ∧ ((p = l j ∧ u = a j) ∨ (p = r j ∧ u = b j))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
