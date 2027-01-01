import GeneralDeltaChallenges.Paper3Compression

/-! # Theorem 6.11, including polarity-specific lifting -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Device Clique Paper.S3

def LiftCliques : Prop :=
  ∀ b n : ℕ, 3 ≤ n → ∃ m : ℕ,
    (∀ {E : Type} [Fintype E] (U V : Space E), distance U V ≤ b →
      HasMinor U (gradient m) → HasMinor V (gradient n)) ∧
    (∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      Compression U V →
      (HasMinor V (gradient m) → HasMinor U (gradient n)) ∧
      (HasMinor (dual V) (gradient m) → HasMinor (dual U) (gradient n)))

/-- IdleStep lets either of the two-step estimates end after the first round.
FirstRank applies even without a hypothesis on the exterior widths. -/
def Stability : Prop :=
  CompressionStability ∧ FirstRank ∧ ExcludeJoins ∧ LiftCliques

end GroupOptimization.GeneralDeltaIP.Astra.Regular
