/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.PolyTime.Init
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomial-time arithmetic on binary naturals

Polynomial-time certificates for arithmetic on the binary encoding `Turing.MultiTapeTM.encNat`
(digits least significant first), the binary counterparts of the unary certificates in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat.lean`. Addition and
multiplication reuse Christian Reitwiessner's plain schoolbook certificates
`Turing.MultiTapeTM.ComputableInO.natAdd` and `Turing.MultiTapeTM.ComputableInO.natMul`. A list is
summed by a left fold whose accumulator grows by at most one digit more than the length of the
element added. Powers of two are computed from a unary exponent by repeated doubling. Comparisons
are the linear-time zip transducers of `Turing.MultiTapeTM.computableInTimeAndSpace_natLt` and
`Turing.MultiTapeTM.computableInTimeAndSpace_natLe`; bitwise OR is that of
`Turing.MultiTapeTM.computableInTimeAndSpace_natOr`. The verifiers and reductions
of the number problems (`Cslib.Complexity.SubsetSum` and its relatives) are built from these.

Truncated subtraction is schoolbook subtraction: a left fold over the digit pairs of both operands
keeps a borrow and appends one difference digit per position. A final borrow means that the
difference is negative; otherwise the digits are read back as a natural
(`Turing.MultiTapeTM.ofBits`, certified by `Turing.MultiTapeTM.Decoder.nat`), dropping trailing
zeros. General powers to a unary exponent are computed by repeated
multiplication.

## Main definitions

* `Turing.MultiTapeTM.BinarySub.subStep`: one round of schoolbook subtraction with a borrow.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsToNat`: binary decoding of arbitrary words.
* `Nat.size_sum_le`: the binary length of a list sum. The binary lengths of sums, products and
  powers (`Nat.size_add_le`, `Nat.size_mul_le`, `Nat.size_pow_le`) are in
  `CslibFrontier/Foundations/Data/Nat/BinarySize.lean`.
* `Turing.MultiTapeTM.BinarySub.sub_eq`: truncated subtraction through the final borrow.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_add`, `.binary_mul`: addition and
  multiplication.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_sum`: plain binary-list summation.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_two_pow`: `2 ^ k` in binary, from `k` in
  unary.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_lt`, `.binary_le`: comparisons.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_sub`: truncated subtraction.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_pow`: a power to a unary exponent.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_add'`, `.binary_lt'`, `.binary_le'`:
  composition rules for `fun_prop`.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_mul'`, `.binary_sub'`, `.binary_pow'`:
  composition rules for `fun_prop`.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_add'`, `.binary_sub'`, `.binary_pow'`: named
  composition rules for plain certificates.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_bitwise`, `.binary_and`, `.binary_or`,
  `.binary_xor`, `.binary_and'`, `.binary_or'`, `.binary_xor'`: bitwise operations on binary
  naturals, and their composition rules.
* `Turing.MultiTapeTM.ComputableInPolyTime.binary_size`, `.binary_min_unary`,
  `.binary_min_unary'`, `.binary_shiftRight`, `.binary_shiftRight'`: bit-length in unary, capping
  a binary natural by a unary bound, and binary right shift.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.binary_testBit`: a bit of a binary number at a
  unary position.
-/

public section

namespace Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-- The binary digits of a natural number, as a raw bit string. -/
@[fun_prop]
theorem natBits : ComputableTidilyInPolyTime Nat.bits encNat encBits := of_eq fun _ => rfl

end Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-! ### Plain polynomial-time automation -/

namespace Turing.MultiTapeTM.ComputableInPolyTime

-- Preserve the original facade's registration scope for captured binary multiplication.
attribute [fun_prop] binary_mul'

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Add computed binary values using the shared plain certificate. -/
theorem binary_add' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => left a + right a) input encNat :=
  binary_add.comp (hleft.prod hright)

/-- Subtract computed binary values using the shared plain certificate. -/
theorem binary_sub' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => left a - right a) input encNat :=
  binary_sub.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime
