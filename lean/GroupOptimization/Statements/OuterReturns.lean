module

public import GroupOptimization.Statements.LinkedFence

/-!
# A cylindrical grid in a fence with returns between its outer thirds

Fence indices start at zero. Each column meets the rows in increasing order.
Even row indices (odd one-based row numbers) visit columns in increasing order,
and odd row indices visit them in decreasing order.
-/

@[expose] public section

namespace GroupOptimization.OuterReturns

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure

universe u

/-- Let `h = ⌊c/3⌋`. Each supplied path starts at the actual finish of a column
in `[c-h, c)` and ends at the actual start of a column in `[0, h)`. The pairing
is free. The linkage gives distinct starts and distinct ends, and its paths may
meet the fence internally. When suffixes designate returns, `R` consists of the
full paths between the actual endpoints. -/
def OuterThirdReturns {V : Type u} {D : Digraph V} {a c r : ℕ}
    (F : AlternatingFence D a c) (R : Linkage D r) : Prop :=
  let h := c / 3
  ∀ i : Fin r,
    (∃ j : Fin c, c - h ≤ j.val ∧ (R.paths i).start = (F.cols.paths j).finish) ∧
    (∃ j : Fin c, j.val < h ∧ (R.paths i).finish = (F.cols.paths j).start)

end GroupOptimization.OuterReturns
