-- Trimmed from upstream commit 6b9cb9dd for this release.
module

import GraphMinor.Surface.Circle
import GraphMinor.Surface.DiscArcs
public import GraphMinor.GM11.Walks
public import GraphMinor.Surface.TopologyStatements

/-!
# Sectors of a disc around a point

Let `v` be an interior point of a closed disc `D`, and let `J_i` be finitely many (at least two)
lines from `v` to the boundary of `D`, which meet only at `v`, and which meet the boundary only at
their other ends. Then the lines cut `D` into closed discs, the sectors, one between each line and
the next in a cyclic order around `v`.

The papers use this picture without comment, whenever they speak of the edges and regions around a
vertex. Here `exists_fanInv` proves it, by adding one line at a time and splitting one sector with
`DiscIArcStatement`. The cyclic order is the function `next`.
-/

public section

namespace GraphMinor.GM11

open Set Topology GraphMinor.Surface unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]

section Lines

/-- The range of an injective curve is a line. -/
theorem isLineWithEnds_range [T2Space S] (f : C(I, S)) (hf : Function.Injective f) :
    IsLineWithEnds (range f) (f 0) (f 1) := by
  let e : I ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf)
      f.continuous.rangeFactorization
  exact ⟨e, rfl, rfl⟩

/-! ## Splitting a sector -/

end Lines

/-! ## The sectors -/


end GraphMinor.GM11
