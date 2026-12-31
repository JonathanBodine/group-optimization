import GeneralDeltaChallenges.DifferenceBlocks

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

def ManyCorners : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    {p q d e : ℕ}, 0 < d → p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
    ∃ k : ℕ, 0 < k ∧ ∀ {V J : Type} [DecidableEq V] [Fintype V] [DecidableEq J]
      {B : Finset V} {f : Finset V → K} {g : Finset V → G} {a : K}
      (U : Finset J) (t : J → Tile V (Fin d)),
      k ≤ U.card → Degree d f → Degree e g → (∀ i ∈ U, (t i).Good B f) →
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (t i).whole (t j).whole) →
      (∀ A : Finset (Fin d), ∀ X ⊆ U,
        let Y := B \ X.biUnion (fun i ↦ (t i).cut A)
        g Y = g B → f Y = a) → False

end GroupOptimization.GeneralDeltaIP.PolyHit
