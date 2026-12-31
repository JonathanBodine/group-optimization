import GeneralDeltaChallenges.HeightContract
import GeneralDeltaChallenges.HeightBound

/-! # Rounding on the support left by a balanced cut -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Finset
open scoped Classical

def Balanced : Prop :=
  ∀ {n k : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
    (F S : Finset (Fin n)) (B : Finset D.V),
    D.Valid → D.Presents U F → S ⊆ F → D.G.Stable B → ¬ D.G.Bad (univ \ B) →
    (∀ v ∈ B, D.Killed S v) → ∀ y, On S y → Roundable U y

end GroupOptimization.GeneralDeltaIP.Terrain
