-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsUnion
public import GraphMinor.Compute.Restrict
import Mathlib.Data.List.GetD

/-!
# The two sides of a split

After a completion that returned new edges `F` and a path `P' = a m b`, line 10 of Algorithm 5.1
splits the instance along `P'`. Side `1` is `P'` together with the vertices that `A` reaches in
`H' - P'`, where `H' = H + F`; side `2` is `P'` together with the other vertices (`sideOne`,
`sideTwo`).

`sideProg i` builds the lists of `H'` (`unionProg`), runs one search in `H' - P'` from the
vertices of `A`, and writes the bit set of side `i` in array `aY`. After the search a vertex has
label `1` when it was reached, `2` when it is on `P'`, and `0` otherwise. So side `1` is the set
of vertices with a label other than `0`, and side `2` the set of vertices with a label other than
`1` (`mem_items_iff` says that the reached vertices are those of `reachOff`).
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### Walks that avoid a set -/

/-! ### Filling an array with computed values -/

/-! ### The program -/

/-- The bit set of the side. -/
abbrev aY : Arr := 54

end GraphMinor.Compute.TwoPaths
