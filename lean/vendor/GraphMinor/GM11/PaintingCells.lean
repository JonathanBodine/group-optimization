-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM11.ArcDrawings

/-!
# The cells of a 2-cell painting

We use the following facts to reduce radial drawings of paintings to radial drawings of drawings.

- `discRay`: in a closed disc with a chart, the line from the centre to a point. Hence a closed disc
  minus finitely many points of its boundary is arc-wise connected (`isPathConnected_disc_sdiff`).
- `isOpenDisc_interior`: the interior of a closed disc in a surface is an open disc.
- `Cell.isClosed_U`, `Cell.closure_sdiff_V`, `Cell.closure_inter_subset_V`: if all regions of
  a painting are open discs, then `U` is closed, a cell is its closure minus the vertices, and two
  cells meet only in vertices.
- `componentsIn_of_partition`: the components of a union of disjoint connected open sets.
-/

@[expose] public section

namespace GraphMinor.GM11

open Set Topology GraphMinor.Surface unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]


/-- A finite set of points, as a drawing with no edges. -/
def pointsDrawing [T1Space S] {A : Set S} (hA : A.Finite) : Drawing S where
  U := A
  V := A
  V_subset_U := Subset.rfl
  isClosed_U := hA.isClosed
  finite_V := hA
  finite_edges := by
    refine finite_empty.subset ?_
    rintro C ⟨⟨x, hx⟩, hsub, -⟩
    simpa using hsub hx
  edge_cond := by
    rintro C ⟨⟨x, hx⟩, hsub, -⟩
    simpa using hsub hx


end GraphMinor.GM11
