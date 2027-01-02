-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Menger
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import GraphMinor.Compute.Bridge13

/-!
# Shared Combinatorial Definitions, Encodings, and Subroutine Specifications for (4.4) and (7.2)

This file provides the combinatorial definitions, flat Word RAM encodings (including the concrete
flat `List ℕ` serialization of a branch-decomposition `(T, τ)`), and the two external subroutine
specifications (`Alg33Spec` for GM XIII Algorithm (3.3), page 72, and `Alg41Spec` for GM XIII
Algorithm (4.1), page 75) used by:
* `GraphMinor.Compute.Algorithm44` (GM XIII Algorithm (4.4), page 77)
* `GraphMinor.Compute.Algorithm72` (GM XIII Algorithm (7.2), page 89)
-/

@[expose] public section

namespace GraphMinor.Compute

open SimpleGraph

/-! ### Section 1: Graph and Digraph Models (GM XIII Section 2, page 68) -/


/-! ### Section 2: Target Digraph Conversion and Model Encodings -/

/-! ### Section 3: Subroutine Specifications (`Alg33Spec`, `Alg41Spec`, `Alg41MultiSpec`)

`FolioSetRep.decodedAt`, `encRootedDigraphModel`, `length_encRootedDigraphModel`,
`encFolioModels`, `Alg33Spec`, and `Alg41Spec` (over `G.toComputeRootedDigraph Z`) are imported
from `GraphMinor.Compute.Join2`. Here we also state `Alg41MultiSpec` (over
`G.toMultiComputeRootedDigraph Z`), which `Join441.lean` proves equivalent to `Alg41Spec`. -/

/-! ### Section 6: Word RAM Array Copy and Word-Size Helpers -/

theorem mul_succ_le_pow_add_two (c m : ℕ) : c * (m + 1) ≤ (m + 2) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hpos : 1 ≤ (m + 2) ^ c := Nat.one_le_pow c (m + 2) (by omega)
    have hm : m ≤ (m + 2) ^ c * m := Nat.le_mul_of_pos_left m hpos
    rw [Nat.pow_succ]
    nlinarith

theorem mul_lt_two_pow_of_wordSize_le {c m w : ℕ} (hc : 1 ≤ c) (hw : wordSize c m ≤ w) :
    c * m < 2 ^ w := by
  have h0 : c * m ≤ c * (m + 1) := by nlinarith
  have h1 : c * m ≤ (m + 2) ^ c := le_trans h0 (mul_succ_le_pow_add_two c m)
  have h2 : (m + 2) ^ c < 2 ^ wordSize c m := pow_lt_two_pow_wordSize hc m
  have h3 : 2 ^ wordSize c m ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  omega

end GraphMinor.Compute
