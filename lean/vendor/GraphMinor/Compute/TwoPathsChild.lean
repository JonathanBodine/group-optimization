-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsSide
import Mathlib.Data.List.GetD

/-!
# The subinstances of a split

`childProg i` replaces the instance in memory by subinstance `i` of line 10 of Algorithm 5.1:

1. `sideProg i` writes the lists of `H' = H + F` and the bit set of side `i`
   (`TwoPathsSide.lean`);
2. `restrictGraphProg` (`Restrict.lean`) writes in `aStart`, `aEnd`, `aEnt` the lists of `H'`
   restricted to side `i`, which is the graph `subGraph H' P' A i` (`restrictGraph_sideFin`);
3. `cycProg i` writes in `aCyc` the cycle `subCycle a b A B m i`: `a A b m⁻¹` for side `1`,
   `b B a m` for side `2`, where `P' = a m b`.

The cycle is built in a scratch array from pieces of `aCyc` and `aNewPath` by the loop `appProg`,
which appends `src[E]` to `dst` for a range of values of a counter, and is then copied back.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### Appending pieces of an array -/

/-! ### The cycle of a subinstance -/

theorem const_eval' {w : ℕ} {s : State} {c : ℕ} (h : c < 2 ^ w) :
    (Expr.const c).eval w s = some c := by simp [Expr.eval, checkWord, h]

theorem len_eval {w : ℕ} {s : State} {x : Arr} {L : List ℕ} (h : s.arrs x = L)
    (hL : L.length < 2 ^ w) : (Expr.len x).eval w s = some L.length := by
  simp [Expr.eval, checkWord, h, hL]

theorem add_eval {w : ℕ} {s : State} {A B : Expr} {a b : ℕ} (hA : A.eval w s = some a)
    (hB : B.eval w s = some b) (h : a + b < 2 ^ w) : (Expr.op .add A B).eval w s = some (a + b) :=
  op_eval hA hB (by simp [BinOp.eval, BinOp.raw, checkWord, h])

theorem sub_eval {w : ℕ} {s : State} {A B : Expr} {a b : ℕ} (hA : A.eval w s = some a)
    (hB : B.eval w s = some b) : (Expr.op .sub A B).eval w s = some (a - b) :=
  op_eval hA hB (by
    have := Expr.eval_lt hA
    simp [BinOp.eval, BinOp.raw, checkWord, show a - b < 2 ^ w by omega])

/-! ### The subinstance -/

end GraphMinor.Compute.TwoPaths
