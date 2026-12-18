module

public import GroupOptimization.Statements.BinaryMatroids

/-!
# MatroidMinors. Binary matroid operations and Tutte's Wheel Theorem

All matroids use finite ambient label types. A single-element extension uses a fresh label in
the same type. A Δ–Y exchange reuses the three triangle labels for the three opposite spokes.
The wheel with `r` spokes has rim vertices numbered from zero in cyclic order.
-/

@[expose] public section

namespace GroupOptimization.MatroidMinors

open Set
open GroupOptimization.BinaryMatroids

variable {α : Type}

/-! ## Series and parallel extensions (Truemper §4.2) -/

/-! ## Triangle–triad exchange (Truemper §4.4) -/

/-! ## The wheel family and the single-element theorem -/

/-- Binary incidence matrix of the wheel with the hub row removed (Truemper 5.2.9).
Row `i` is rim vertex `i`. Column `j < r` is the spoke to vertex `j`, and column `r + j`
for `j < r` joins `j` to `(j + 1) % r`. Thus the spokes are the identity block. -/
def wheelMatrix (r : ℕ) : Matrix (Fin r) (Fin (r + r)) (ZMod 2) :=
  tableau (fun i j : Fin r ↦
    (if i = j then 1 else 0) + (if i.val = (j.val + 1) % r then 1 else 0))

/-- The labelled cycle matroid M(Wᵣ) on all `2r` columns. -/
def IsStandardWheel (r : ℕ) (W : Matroid (Fin (r + r))) : Prop :=
  W.E = univ ∧ Represents (wheelMatrix r) W

/-- An isomorphic copy of M(Wᵣ). Its ground is the image of the wheel edge labels,
which may be a proper subset of the ambient type. -/
def IsWheelOfOrder (r : ℕ) (M : Matroid α) : Prop :=
  ∃ (W : Matroid (Fin (r + r))) (label : Fin (r + r) ↪ α),
    IsStandardWheel r W ∧ W.mapEmbedding label = M

/-- The 3-connected wheel family starts at M(W₃), the cycle matroid of K₄. -/
def IsWheel (M : Matroid α) : Prop :=
  ∃ r, 3 ≤ r ∧ IsWheelOfOrder r M

/-- Either delete or contract exactly one ground element and retain 3-connectivity. -/
def HasThreeConnectedReduction (M : Matroid α) : Prop :=
  ∃ e ∈ M.E, KConnected 3 (M.delete {e}) ∨ KConnected 3 (M.contract {e})

/-- A wheel with at least three spokes is a 3-connected binary matroid of rank `r`.
Every single-element deletion or contraction destroys its 3-connectivity. -/
def WheelLaws (M : Matroid α) : Prop :=
  ∀ r, 3 ≤ r → IsWheelOfOrder r M →
    Binary M ∧ rank M M.E = r ∧ KConnected 3 M ∧ ¬ HasThreeConnectedReduction M

/-- Tutte's Wheel Theorem for binary matroids (Truemper 7.3.3, pp. 159–160).
Every 3-connected nonwheel with at least six elements has a 3-connected single-element minor. -/
def WheelTheorem (M : Matroid α) : Prop :=
  Binary M → KConnected 3 M → 6 ≤ M.E.ncard → ¬ IsWheel M → HasThreeConnectedReduction M

end GroupOptimization.MatroidMinors
