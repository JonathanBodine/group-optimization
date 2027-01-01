import GeneralDeltaChallenges.AstraWalksEnds

/-! # Witnesses on the linearly read Euler tour -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


def Interval (X : Finset ℕ) := ∀ i ∈ X, ∀ j ∈ X, ∀ k, i ≤ k → k ≤ j → k ∈ X

def Before (X Y : Finset ℕ) := ∀ i ∈ X, ∀ j ∈ Y, i < j

def orient (r : Bool) (x : State V) := if r then mate x else x

def prior (r : Bool) (i j : ℕ) := if r then j < i else i < j

namespace Tour

variable {S : Finset I} (T : Tour f S)

def innerEdges (X : Finset ℕ) :=
  (X.filter (fun i ↦ i+1 ∈ X)).image T.edge

/-- Adjacent intervals can be merged. -/
def Witness (X : Finset ℕ) :=
  X ⊆ range S.card ∧ (∃ P : Bool → Finset ℕ, (∀ b, Interval (P b)) ∧ X = P false ∪ P true) ∧
  ∃ W ⊆ T.innerEdges X, Word f W ∨ Negative f W

def height (a q : ℕ) := max (q+1) (4*(a+1))
def witnessBudget (a q : ℕ) := a + 18^(17 * height a q + 1)

def DisjointWitnesses : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (a q : ℕ),
    FewWords f a → FewCycles f q → ∀ {J : Type} [Fintype J] (X : J → Finset ℕ),
    (∀ j, T.Witness (X j)) → Pairwise (fun i j ↦ Disjoint (X i) (X j)) →
    Fintype.card J < witnessBudget a q

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
