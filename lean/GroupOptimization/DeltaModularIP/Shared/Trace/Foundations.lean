import GroupOptimization.DeltaModularIP.Shared.Binary.LinearWidth

/-! # Trace pairs across a replacement cut

In the replacement step, each shore reads a common
parameter. The input and its comparison may use different parameter sets.
The two readings of the same local word form a trace pair.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Trace

open Module Replication

/-- A local projection and its surjective reading of the shared parameters.
Only the restriction of the linear map to the local space matters. -/
structure Side (K : Type) [Field K] (X Z : Type) where
  space : Submodule K (X → K)
  trace : (X → K) →ₗ[K] (Z → K)
  onto : space.map trace = ⊤

variable {K X Y Z W : Type} [Field K]

/-- Local words that require no support on the opposite shore. -/
def Side.privateSpace (A : Side K X Z) : Submodule K (X → K) :=
  A.space ⊓ LinearMap.ker A.trace

/-- Independent local words with equal traces. -/
def glue (A : Side K X Z) (B : Side K Y Z) : Submodule K (X ⊕ Y → K) :=
  Binary.directSum A.space B.space ⊓ LinearMap.ker
    (A.trace.comp (read K Sum.inl) - B.trace.comp (read K Sum.inr))

/-- Trace pairs witnessed by a single word in both projections. -/
def pairs (A : Side K X Z) (R : Side K X W) : Submodule K ((Z → K) × (W → K)) :=
  (A.space ⊓ R.space).map (A.trace.prod R.trace)

end GroupOptimization.DeltaModularIP.Shared.Trace
