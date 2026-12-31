import GeneralDeltaChallenges.BlockSupply
import GeneralDeltaChallenges.PrimeBit

/-! # Lifting positive returns through coprime factors -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

def CoprimeEscape : Prop :=
  ∀ {K G : Type} [AddCommGroup K] [Fintype K] [AddCommGroup G] [Fintype G]
    {p q d e : ℕ}, p.Coprime q → (∀ x : K, p • x = 0) → (∀ x : G, q • x = 0) →
    PositiveReturn G e → Escape K G d e

def GroupLift : Prop :=
  PrimeBit → CoprimeEscape →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (e : ℕ), PositiveReturn G e

end GroupOptimization.GeneralDeltaIP.PolyHit
