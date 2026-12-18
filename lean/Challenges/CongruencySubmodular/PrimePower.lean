module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Proposition 4.1. Exact bound for prime-power order
-/

@[expose] public section

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open GroupOptimization.Positive GroupSFM
open scoped Classical

/-- Section 4, after Proposition 4.1. For every target, Enum(h) lists every
inclusion-minimal optimum. This includes the cardinality congruences in Table 1
by taking coordinate i of each label to be the indicator of membership in Vᵢ. -/
def EnumerationDepth (G : Type) [AddCommGroup G] [DecidableEq G] (h : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), RingFamily L →
    ∀ f : Finset V → ℚ, SubmodularOn L f →
    ∀ (labels : V → G) (r : G) (S : Finset V),
      Minimal (Minimizes (fiber L labels r) f) S → Listed h L f S

/-- Proposition 4.1 (Exact bound for prime-power order) and the depth assertion
following its proof. The least universal transversal bound and the exact
enumeration depth are both ∑ i, (ℓ ^ μ i − 1). The lower example has that many
vertices, with each standard generator repeated one less than its order. -/
theorem primePower (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type} [Fintype ι] (μ : ι → ℕ) :
    let G := ∀ i, ZMod (ℓ ^ μ i)
    let h := ∑ i, (ℓ ^ μ i - 1)
    -- The vertices in block i are the copies of generator i.
    let V := Σ i, Fin (ℓ ^ μ i - 1)
    let labels : V → G := fun v ↦ Pi.single v.1 1
    IsLeast (transversalBounds G) h ∧ EnumerationDepth G h ∧ CardinalityExample labels h := by
  sorry

end CongruencySubmodular

end GroupOptimization
