import GroupOptimization.Statements.BrambleWall
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# From an integral packing limit to a fractional bound

A nonempty finite vertex set with a successor at every vertex
contains a directed cycle. This presentation allows extra vertices,
repeated cycles in a fractional packing, and loops in the ambient graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset BrambleWall LinkageWall

variable {V : Type}

/-- Every vertex in the nonempty set has a successor in it. -/
def Live (D : Digraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, D.Adj x y

def Limit (P : Finset V → Prop) (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ f : Fin n → Finset V, (∀ i, P (f i)) →
    Pairwise (fun i j ↦ Disjoint (f i) (f j)) → n ≤ k

def Load {ι : Type} [Fintype ι] [DecidableEq V] (f : ι → Finset V)
    (w : ι → ℝ) (u : ℝ) : Prop :=
  ∀ v, (∑ i, if v ∈ f i then w i else 0) ≤ u

def WallRings : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {D : Digraph V},
    2 ≤ q → WallSubdivision D q →
      ∃ f : Fin q → Finset V, (∀ i, Live D (f i)) ∧
        Pairwise (fun i j ↦ Disjoint (f i) (f j))

def DirectedPacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V), Limit (Live D) k → ∀ {ι : Type} [Fintype ι]
    (f : ι → Finset V) (w : ι → ℝ), (∀ i, Live D (f i)) →
      (∀ i, 0 ≤ w i) → Load f w 1 → ∑ i, w i ≤ (b : ℝ)

end GroupOptimization.GeneralDeltaIP.Packing
