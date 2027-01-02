-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Isometry
public import GraphMinor.Surface.Cap
public import GraphMinor.Surface.ChartCells

/-!
# Fans in a closed disc

A closed disc with marked points on its boundary is cut into triangles by arcs from one boundary point to the other marked points (`exists_disc_fan`). We use it to triangulate a surface, which is what the Euler count of Graph Minors XIX, (6.5) (page 341) needs.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

variable {X : Type} [TopologicalSpace X]

variable [T2Space X]

/-- `{x}` joined to the part of a line off its two ends is preconnected. -/
theorem IsLineWithEnds.isPreconnected_diff_right {L : Set X} {u v : X} (h : IsLineWithEnds L u v) :
    IsPreconnected (L \ {v}) := by
  refine h.isPreconnected_diff.subset_closure (fun x hx => ⟨hx.1, fun h' => hx.2 (.inr h')⟩) fun x hx => ?_
  exact h.subset_closure_diff hx.1

end GraphMinor.Surface
