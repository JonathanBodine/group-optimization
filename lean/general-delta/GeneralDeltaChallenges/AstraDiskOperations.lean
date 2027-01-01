import GeneralDeltaChallenges.ExteriorVertex
import GeneralDeltaChallenges.TransportPairs

/-! # Adjoining a graph, vertex identifications, physical minors and joining -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Transport Exterior Clique
open scoped Classical

variable {E F M N V : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N] [Fintype V]

/-- Incidence applied to the edge flow. -/
def incidence (a b : F → V) := (LinearMap.toMatrix' (cuts a b)).vecMulLinear

def GraphExtension : Prop :=
  ∀ {E F M N V : Type} [Fintype E] [Fintype F] [Fintype M] [Fintype N] [Fintype V]
    (T : Relations.Rel E M) (a b : F → V) (p : M → V) (q : N → V),
    let T' := series T (edgeSide a b (Sum.elim p q) univ)
    (∀ w x u, Sum.elim (Sum.elim w x) u ∈ T' ↔
      ∃ φ, Sum.elim w (φ ∘ p) ∈ T ∧ x = cuts a b φ ∧ u = φ ∘ q) ∧
    (∀ y x v', Sum.elim (Sum.elim y x) v' ∈ dual T' ↔
      ∃ v, Sum.elim y v ∈ dual T ∧ incidence a b x + push p v + push q v' = 0) ∧
    ∀ k, repair (dual T) k → repair (dual T') k

def Identification : Prop :=
  PushDual ∧ RestrictVertex ∧ ∀ {M N : Type} [Fintype M] [Fintype N] (p : M → N)
    (x : Bits M) (j : N), push p x j = ∑ i, if p i = j then x i else 0

/-- D.52. The last conclusion uses common physical labels for the two
shores, extending by zero off each shore. The corresponding vertex
relation is coeff, which restricts the dual to its own physical shore. -/
def VertexOperations : Prop :=
  GraphExtension ∧ Identification ∧ (MinorDual ∧ MinorBounds) ∧ VertexJoin

end GroupOptimization.GeneralDeltaIP.Astra.Disk
