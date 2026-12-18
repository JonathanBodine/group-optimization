module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.TreeMarkers

/-!
# The output arrays of the signed decomposition
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupSFM.Machine.Value

open Assembly StarRefinement

variable {v e b k : ℕ}

/-- Theorem 5.1 stores graph endpoints as integer-valued rational registers.
Each uses one word regardless of magnitude. Table access uses separate natural indices.
The machine has no instruction converting a register to an index. -/
def slotIDs (a : Fin e → ℕ) := rats fun i ↦ (a i : ℚ)

/-- The vertex count and endpoint arrays of a graph node in Theorem 5.1. -/
def signedGraph (G : Graph v e) :=
  pair (.rat v) (.pair (.slotIDs fun i ↦ (G.tail i).val) (.slotIDs fun i ↦ (G.head i).val))

/-- Node tags 0, 1 and 2 in Theorem 5.1 select a circulation, a tension or a matrix. -/
def signedDisplay : Display e → Value
  | .graphic _ G => .pair (.idx 0) (.signedGraph G)
  | .cographic _ G => .pair (.idx 1) (.signedGraph G)
  | .matrix _ A => .pair (.idx 2) (.integerMatrix A)

/-- In Theorem 5.1 the tag is the marker size, with dummy false for the empty set. -/
def bagSlot : Slot e → Value
  | .empty => .pair (.idx 0) (.bit false)
  | .single i => .pair (.idx 1) (.idx i.val)
  | .triple f => .pair (.idx 3) (.vec 3 fun i ↦ .idx (f i).val)

/-- Theorem 5.1 pairs each optional position with a presence flag. Ignore zero when the flag is
false. -/
def occurrence {e} (o : Option (Fin e)) : Value :=
  .pair (.bit o.isSome) (.idx ((o.map Fin.val).getD 0))

/-- The root and parent-child array specify the tree of Theorem 5.1. -/
def branchEnds (T : Rooted b k) : Value :=
  .pair (.idx T.root.val)
    (.vec k fun j ↦ .pair (.idx (T.parent j).val) (.idx (T.child j).val))

end GroupSFM.Machine.Value

end GroupOptimization
