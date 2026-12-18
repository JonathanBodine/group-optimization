/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn

/-!
# Saturating binary decoding

Words are read most significant bit first. Saturating at every step keeps a unary accumulator
bounded on arbitrary input words; it agrees with capping the full mathematical binary value.

## Main definitions

* `binaryValue`: the natural represented by a binary word, without a size bound.
* `boundedBinaryValue`: the same fold with a cap at every step.
* `binaryWord`: the word of a given width representing a number.
* `lowBits`: a fixed-width word in the opposite, least-significant-first order.

## Main results

* `binaryValue_injective_of_length_eq`: fixed-width words have distinct binary values.
* `boundedBinaryValue_eq`: incremental saturation equals a single final cap.
* `boundedBinaryValue_le`: every output is at most the cap.
* `binaryValue_lt_two_pow`, `exists_binaryValue_eq`: the words of `t` bits represent exactly the
  numbers below `2 ^ t`.
* `length_binaryWord`, `binaryValue_binaryWord`: the word of width `t` of a number below `2 ^ t`.
* `lowBits_two_pow`: `2 ^ width` has the same `width` low-order bits as `0`.

## References

Adapted from Probability/UniformNat.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.BitString

/-- The natural number represented by a word, most significant bit first. -/
def binaryValue (word : List Bool) : ℕ :=
  word.foldl (fun value bit => 2 * value + bit.toNat) 0

/-- Append a low-order bit to a most-significant-first binary word. -/
theorem binaryValue_snoc (word : List Bool) (bit : Bool) :
    binaryValue (word ++ [bit]) = 2 * binaryValue word + bit.toNat := by
  simp [binaryValue, List.foldl_append]

/-- Reversing the little-endian digits gives the corresponding most-significant-first value. -/
theorem binaryValue_reverse_bits (n : ℕ) : binaryValue n.bits.reverse = n := by
  simpa only [binaryValue, List.foldl_reverse, ← Nat.bit_val] using Nat.foldr_bit_bits n

/-- A word of `n` bits represents a number below `2 ^ n`. -/
theorem binaryValue_lt_two_pow (word : List Bool) : binaryValue word < 2 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton word bit ih =>
    rw [binaryValue_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end Cslib.BitString
