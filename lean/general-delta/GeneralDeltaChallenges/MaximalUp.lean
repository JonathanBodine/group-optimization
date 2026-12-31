import GeneralDeltaChallenges.RowProfiles
import GeneralDeltaChallenges.CubeDegree

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

def MaximalUp : Prop :=
  ∀ (K : Type) [AddCommGroup K] [Fintype K] (d : ℕ), ∃ n : ℕ,
    ∀ {V : Type} [DecidableEq V] [Fintype V] {L : Finset (Finset V)}
      {F : Finset V → ℚ} {M : ℚ} {f : Finset V → K},
    Reward L F → 0 ≤ M → (∀ S ∈ L, F S ≤ M) → Degree d f →
    ∃ B P : Finset V, Up (rows L F) B ∧ f B = f ∅ ∧ -(n : ℚ) * M ≤ F B ∧
      P.card ≤ n ∧ ∀ X ∈ rows L F, Disjoint X P → X ⊆ B

end GroupOptimization.GeneralDeltaIP.PolyHit
