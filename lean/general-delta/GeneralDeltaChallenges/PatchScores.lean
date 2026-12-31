import GeneralDeltaChallenges.Mirror

/-! # Turning a padded cover into scores with small variation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

def PatchScores : Prop :=
  ∀ l : ℕ, ∀ δ H : ℝ, 0 < δ → 0 < H → ∃ R : ℕ,
    ∀ {V : Type} [Fintype V] (G : Mirror V), G.Padded univ R l →
    ∀ (arc : V → V → Prop) (blocked : V → Prop), (∀ u v, arc u v → G.adj u v) →
      ∃ D : Patch V l, D.arc = arc ∧ D.blocked = blocked ∧
        D.Good δ H ∧ ∀ i, G.Coherent (D.sheet i)

end GroupOptimization.GeneralDeltaIP.Gain
