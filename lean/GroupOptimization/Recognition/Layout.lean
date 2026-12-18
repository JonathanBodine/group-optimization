import Challenges.GroupConstrainedIP.TreeEncoding
import GroupOptimization.Statements.LaminarTrees
import GroupOptimization.Minimization.Vectors

/-!
# Layout of the signed decomposition in the arithmetic machine

All IDs, labels, graph vertex names and graph vertex counts are
integer-valued rational registers. In particular a sparse graph with
many unnamed isolated vertices induces no loop over those vertices.
Actual list and vector lengths are unary. The display tags follow StarRefinement,
in order graphic, cographic, signed matrix. Supplements follow LaminarTrees.
-/

namespace GroupOptimization.GroupSFM.Machine.Value

open StarRefinement LaminarTrees

variable {v e : ℕ}

def signedBag (b : Bag) :=
  pair (.pair (.rat b.id) (.idx b.edges)) (.pair (.pair (.slotIDs b.label)
    (.vec b.edges fun i ↦ .bit (b.neg i))) (.signedDisplay b.rep))

def signedLink (l : Link) :=
  pair (.pair (.rat l.id) (.pair (.rat l.left) (.rat l.right)))
    (.list (fun a : ℕ ↦ .rat a) l.keys)

def signedTree (T : SumTree) :=
  pair (.list signedBag T.bags) (.list signedLink T.links)

def signedExtra : (d : Display e) → Supplement d → Value
  | .graphic .., B => .mat (B.matrix.map Int.cast)
  | .cographic .., B => .mat (B.matrix.map Int.cast)
  | .matrix .., f => .vec e fun i ↦ .idx (f i).val

def decomposition (o : Output) :=
  pair (.signedTree o.tree) (.vec o.tree.bags.length fun i ↦
    .signedExtra (o.tree.bags.get i).rep (o.extra i))

end GroupOptimization.GroupSFM.Machine.Value
