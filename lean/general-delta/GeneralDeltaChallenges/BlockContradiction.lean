import GeneralDeltaChallenges.BlockSupply

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def BlockContradiction : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    {p q d e : ℕ}, 0 < d → p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
    PositiveReturn G e → (∀ m : ℕ, 0 < m → Supply K G d e m) → Escape K G d e

end GroupOptimization.GeneralDeltaIP.PolyHit
