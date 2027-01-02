import GroupOptimization.DeltaModularIP.Shared.CapPrune.Keep
import GroupOptimization.DeltaModularIP.Shared.SignLift.Support
import GroupOptimization.DeltaModularIP.Shared.Wall.Steps

/-! # Starting compression with all three localization conclusions in either polarity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall Device

def First (P : Pattern) :=
  ∀ d p g, Settings d p g → ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    ∀ need : ℕ → ℕ, ∃ H r₁ : ℕ, ∀ r, r₁ ≤ r →
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Test d p g L → Given L r a b c →
        ∃ h ≤ H, ∃ (M : Type) (_ : Fintype M) (V W : Space M),
          Step (modTwo L) V h ∧ distance V W ≤ h ∧ P W (need h)

end GroupOptimization.DeltaModularIP.Shared.RationalWall

end
