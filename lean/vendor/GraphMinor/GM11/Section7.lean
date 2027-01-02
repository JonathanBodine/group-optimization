-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM11.Defs
import Mathlib.Topology.UnitInterval

/-!
# Graph Minors XI, Section 7: some topological lemmas

This file proves the point-set lemmas of Section 7 of Graph Minors XI that need no input on
surfaces: (7.7), which says that two subsets with connected, disjoint boundaries are nested, and
(7.10), which cuts an arc-connected set along a closed set with arc-connected boundary.

The boundary `bd(X)` of the paper is `subBd X`, which is the frontier of `X`.
-/

@[expose] public section

namespace GraphMinor.GM11

open Set Topology GraphMinor.Surface unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]

theorem subBd_eq_frontier (X : Set S) : subBd X = frontier X := by
  rw [frontier_eq_closure_inter_closure, subBd, compl_eq_univ_sdiff]

end GraphMinor.GM11
