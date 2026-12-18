/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Lemmas

/-!
# Polynomial-time primitives and arithmetic on rational numbers

Polynomial-time certificates for `Turing.MultiTapeTM.encRat`: extracting the signed binary
numerator and binary denominator, casting integers, constructing normalized quotients
`Rat.divInt`, arithmetic (`-`, `⁻¹`, `+`, `-`, `*`, `/`), and zero/order comparisons.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.rat_pair`: projecting `q : ℚ` to `(q.num, q.den)`.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_num`, `.rat_den`: extracting numerator/denominator.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_intCast`: casting `ℤ → ℚ`.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_divInt`, `.rat_divInt'`: normalized quotient.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_neg`, `.rat_inv`, `.rat_add`, `.rat_sub`,
  `.rat_mul`, `.rat_div` and primed composition rules: rational field operations.
* `Turing.MultiTapeTM.ComputableInPolyTime.rat_isZero`, `.rat_eq`, `.rat_le`, `.rat_lt` and primed
  composition rules: rational zero, equality, and order tests.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Casting a binary integer `z : ℤ` to `(z : ℚ)` is computable in polynomial time under
`encIntBin` and `encRat`. -/
@[fun_prop]
theorem rat_intCast :
    ComputableInPolyTime (fun z : ℤ => (z : ℚ)) encIntBin encRat := by
  have h : ComputableInPolyTime (fun z : ℤ => (z, (1 : ℕ))) encIntBin encRatData := by
    fun_prop
  exact h.of_enc_eq fun z => by
    change encPair encIntBin encNat ((z : ℚ).num, (z : ℚ).den) =
      encPair encIntBin encNat (z, 1)
    rw [Rat.num_intCast, Rat.den_intCast]

attribute [local irreducible] encRat encIntBin encNat

end Turing.MultiTapeTM.ComputableInPolyTime
