import GeneralDeltaChallenges.FlowEqualityPlane

/-! # Projected infinitesimal identities for skew responses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K U : Type} [Field K]

def wedge (x y : U → K) := vecMulVec x y - vecMulVec y x

def Kills [Fintype U] (W : Submodule K (U → K)) (u : U → K) :=
  ∀ z ∈ W, z ⬝ᵥ u = 0

def Rule [Fintype U] (W : Submodule K (U → K)) (s : K) (x y a b : U → K) :=
  ∀ u, Kills W u → (s • wedge x y - wedge a b) *ᵥ u ∈ W

def WedgePlane : Prop :=
  ∀ {K U : Type} [Field K] [Fintype U] (W : Submodule K (U → K)) (s : K)
    (x y a b : U → K), s ≠ 0 → Rule W s x y a b → Independent W x y →
    W ⊔ plane K x y = W ⊔ plane K a b

def WedgeProduct : Prop :=
  ∀ {K U : Type} [Field K] [Fintype U] (W : Submodule K (U → K)) (s : K)
    (x y a b : U → K), Rule W s x y a b → Independent W x y →
    ∀ c d : K, a - c • x ∈ W → b - d • y ∈ W → c*d = s

end GroupOptimization.GeneralDeltaIP.Flow.Equality
