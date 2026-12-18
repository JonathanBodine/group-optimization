module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Proposition A.2. Lower bound for undirected cuts
-/

@[expose] public section

noncomputable section
namespace GroupOptimization

namespace Undirected

open Finset GroupSFM

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Proposition A.2. An undirected edge has two endpoints and a nonnegative integer capacity. -/
structure Edge (V : Type*) where
  u : V
  v : V
  capacity : ℕ

/-- Proposition A.2. An edge contributes its capacity exactly when its endpoints separate. -/
def price (A : Finset V) (e : Edge V) : ℤ :=
  if (e.u ∈ A ↔ e.v ∈ A) then 0 else e.capacity

/-- Proposition A.2. The cut capacity is the sum over all edges. -/
def value (edges : List (Edge V)) (A : Finset V) : ℤ := (edges.map (price A)).sum

/-- Proposition A.2. The source side contains s and excludes t. -/
def sides (s t : V) := pin univ {s} {t}

end Undirected

namespace CongruencySubmodular

open Finset GroupSFM

/-- Proposition A.2 (Lower bound for undirected cuts). On 4579 vertices there is an
undirected s–t cut instance with nonnegative integer capacities where Enum(5) misses
every minimum cut whose source side must have size one modulo six. -/
theorem undirectedCuts :
    -- V lets the points, auxiliary vertices and terminals retain their names.
    -- Its cardinality is fixed at 4579.
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 4579 ∧
      ∃ s t : V, s ≠ t ∧ ∃ edges : List (Undirected.Edge V),
        EnumerationFailsModSix (Undirected.sides s t) (Undirected.value edges) 1 := by
  sorry

end CongruencySubmodular

end GroupOptimization
