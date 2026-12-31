import GeneralDeltaChallenges.Cost

/-! # Trace pairs across a replacement cut

In the replacement step of c9bda9ed600fb6d0, each shore reads a common
parameter. The input and its comparison may use different parameter sets.
The two readings of the same local word form a trace pair.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Trace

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

/-- Projection, zero extension, dimension and order of a glued space. -/
def GlueStructure : Prop :=
  ∀ {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    (A : Side K X Z) (B : Side K Y Z),
    copies (glue A B) Sum.inl = A.space ∧ copies (glue A B) Sum.inr = B.space ∧
    (∀ x : X → K, Sum.elim x (0 : Y → K) ∈ glue A B ↔ x ∈ A.privateSpace) ∧
    (∀ y : Y → K, Sum.elim (0 : X → K) y ∈ glue A B ↔ y ∈ B.privateSpace) ∧
    finrank K (glue A B) = finrank K A.privateSpace + finrank K B.privateSpace + Nat.card Z ∧
    Binary.cutOrder (glue A B) (Set.range Sum.inl) = Nat.card Z

/-- The intersection term counts the trace pairs simultaneously realizable
on both shores. The addition form avoids truncated subtraction. -/
def CostIdentity : Prop :=
  ∀ {K X Y Z W : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (A : Side K X Z) (B : Side K Y Z) (R : Side K X W) (S : Side K Y W),
    Binary.codimSum (glue A B) (glue R S) + 2 * finrank K ↥(pairs A R ⊓ pairs B S) =
      Binary.codimSum A.privateSpace R.privateSpace +
      Binary.codimSum B.privateSpace S.privateSpace + Nat.card Z + Nat.card W

end GroupOptimization.GeneralDeltaIP.Trace
