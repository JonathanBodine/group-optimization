import GeneralDeltaChallenges.Test
import GeneralDeltaChallenges.Spectral
import GeneralDeltaChallenges.Components

/-!
# Internal four-connectivity and the depth test

Decomposition of the reduction in 8714688ae8ac4533. The distance of
an internally four-connected space can be controlled before proving
the result that restores an arbitrary space from those minors. The
latter problem is isolated as `Core.Restoration`.
-/

namespace GroupOptimization.GeneralDeltaIP.Core

open Binary Cap Saturation

variable {ι : Type} (L : Submodule ℚ (ι → ℚ))

/-- Internal four-connectivity is required over the rationals here. -/
def Bound (b : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)), Minor L M → InternalFour M → d₂ M ≤ b

/-- Alternative form of the test for normalized caps up to three. -/
def ByParts (w a : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)), Minor L M →
    1 < rho M → InternalFour M → InternalFour (modTwo M) → Requirement w w M →
      (rho M ≤ 3 → ComponentTest (modTwo M) a) ∧ (3 < rho M → d₂ M ≤ a)

def Smaller [Fintype ι] (A : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)), Minor L M →
    spectrumCard M < spectrumCard L → d₂ M ≤ A

/-- An explicit estimate on failure at any depth. -/
def Failure : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (D A w n : ℕ),
    rho L ≤ D → Smaller L A → ¬Requirement w n L →
      d₂ L ≤ 2 * A + n * (w + 2 * Nat.log 2 D)

/-- The distance of every rationally internally four-connected minor,
assuming a bound on the minors of strictly smaller spectral cardinality. -/
def Estimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (D A w a : ℕ),
    3 ≤ w → rho L ≤ D → Smaller L A → Tested w a L →
      Bound L (max a (2 * A + w * (w + 2 * Nat.log 2 D)))

def PartTest : Prop :=
  ∀ {ι : Type} (L : Submodule ℚ (ι → ℚ)) (w a : ℕ), ByParts L w a ↔ Tested w a L

/-- Restore a space from bounds on its internally four-connected minors. -/
def Restoration : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ b : ℕ, ∃ a : ℕ,
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → Bound L b → d₂ L ≤ a

/-- The tested-minor bound, with one constant for each choice of D, w and a. -/
def TestedBound : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ w : ℕ, 3 ≤ w → ∀ a : ℕ, ∃ b : ℕ,
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → Tested w a L → d₂ L ≤ b

def Equivalence : Prop := Restoration ↔ TestedBound

end GroupOptimization.GeneralDeltaIP.Core
