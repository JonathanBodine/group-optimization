module

public import GroupOptimization.Statements.FenceClosure

/-!
# An alternating fence from ordered traversals

All path positions and family indices start at zero. A square fence of order `s`
has `2 * s` rows and `s` columns. Each column visits the rows in increasing order.
Even row indices (odd one-based row numbers) visit columns in increasing order,
and odd row indices visit them in decreasing order.
-/

@[expose] public section

namespace GroupOptimization.FenceTraversals

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure

universe u

variable {V : Type u} {D : Digraph V} {k w : ℕ}

/-- Every traversal meets every longitudinal path. Along each longitudinal path,
all contacts with an earlier traversal precede all contacts with a later traversal.
A traversal may visit the same longitudinal path several times. -/
def OrderedTraversals (L : Linkage D k) (C : Linkage D w) : Prop :=
  (∀ j i, ∃ x ∈ (L.paths j).verts, x ∈ (C.paths i).verts) ∧
  ∀ j i i', i < i' → PrecedesOn (L.paths j) (C.paths i) (C.paths i')

/-- Hull `j` is the directed subpath of longitudinal path `j` from its first
through its last contact with any traversal, including both contacts. -/
def IsContactHullFamily (L : Linkage D k) (C : Linkage D w) (H : Linkage D k) : Prop :=
  ∀ j, (H.paths j).IsSubpath (L.paths j) ∧
    ∀ x, x ∈ (H.paths j).verts ↔ x ∈ contactHull (L.paths j) {v | C.UsesVertex v}

end GroupOptimization.FenceTraversals
