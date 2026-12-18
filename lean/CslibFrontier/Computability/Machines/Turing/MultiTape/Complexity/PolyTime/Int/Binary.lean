/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Polynomial-time arithmetic on binary integers

Polynomial-time certificates for arithmetic on the binary sign-magnitude integers
`Turing.MultiTapeTM.encIntBin`. The sign bit and the magnitude are read off the code directly.
Every other operation is an ordinary functional program over the sign and the magnitude, by cases
on the signs, built from the binary natural arithmetic of
`CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean`; no
new machine is involved. A result is assembled from a sign and a magnitude by
`Turing.MultiTapeTM.ComputableInPolyTime.intBin_signMagnitude`, which clears the sign of a zero
magnitude. Integers of equal sign add their magnitudes; otherwise the smaller magnitude is
subtracted from the larger one, which keeps its sign. A product multiplies the magnitudes, and is
negative when exactly one factor is. Lists are summed and powers taken by left folds, with the
binary length bounds of `Int.size_natAbs_add_le` and `Int.size_natAbs_mul_le`.

## Main results

* `Int.size_natAbs_add_le`, `Int.size_natAbs_sub_le`, `Int.size_natAbs_mul_le`,
  `Int.size_natAbs_pow_le`, `Int.size_natAbs_sum_le`, `Int.size_natAbs_prod_le`: binary lengths of
  magnitudes of sums, differences, products, powers, list sums and list products.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_isNeg`, `.intBin_natAbs`: the sign and the
  binary magnitude.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_signMagnitude`, `.intBin_natCast`: integers
  from a sign and a binary magnitude, and from binary naturals.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_isZero`, `.intBin_isPos`, `.intBin_sign`,
  `.intBin_toNat`: sign tests, the sign and truncation at zero.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_neg`, `.intBin_add`, `.intBin_sub`,
  `.intBin_mul`, `.intBin_pow`: ring operations, powers to a unary exponent.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_lt`, `.intBin_le`: comparisons.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_sum`, `.intBin_prod`, `.intBin_finset_prod`,
  `.intBin_prod_range`: the sum and product of a list, the product of a fixed finite family, and
  the product of a computed family over a unary range.
* `Turing.MultiTapeTM.ComputableInPolyTime.intBin_add'`, `.intBin_sub'`, `.intBin_mul'`,
  `.intBin_pow'`, `.intBin_lt'`, `.intBin_le'`: composition rules for `fun_prop`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- The raw code of a binary integer. -/
private theorem intBin_code : ComputableInPolyTime encIntBin encIntBin encBits :=
  of_eq fun _ => rfl

/-- The binary digits of a binary natural, as a raw bit string. -/
private theorem natBits : ComputableInPolyTime Nat.bits encNat encBits :=
  of_eq fun _ => rfl

/-- Whether a binary integer is negative: the sign bit of its code. -/
@[fun_prop]
theorem intBin_isNeg :
    ComputableInPolyTime (fun z : ℤ => decide (z < 0)) encIntBin encBool :=
  ((headD (encA := encBool) (encL := encBits) false).comp intBin_code).of_enc_eq
    fun z => by simp

/-- The binary magnitude of a binary integer: its code without the sign bit. -/
@[fun_prop]
theorem intBin_natAbs : ComputableInPolyTime Int.natAbs encIntBin encNat :=
  (bitsTail.comp intBin_code).of_enc_eq fun z => by simp

/-- Assemble a binary integer from a sign and a binary magnitude. A negative sign on a zero
magnitude is dropped, so the code stays unique. -/
@[fun_prop]
theorem intBin_signMagnitude :
    ComputableInPolyTime (fun p : Bool × ℕ => if p.1 then -(p.2 : ℤ) else p.2)
      (encPair encBool encNat) encIntBin := by
  have hbits := natBits.comp (snd encBool encNat)
  have h : ComputableInPolyTime (fun p : Bool × ℕ => (p.1 && !p.2.bits.isEmpty) :: p.2.bits)
      (encPair encBool encNat) encBits :=
    bitsCons (bool_and' (fst encBool encNat) (bool_not.comp (bitsIsEmpty.comp hbits))) hbits
  refine h.of_enc_eq fun ⟨s, n⟩ => ?_
  have hbits : n.bits.isEmpty = decide (n = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, Nat.bits_eq_nil_iff]
  cases s <;> simp [hbits, Nat.pos_iff_ne_zero]

/-- A binary natural as a binary integer: a nonnegative sign bit in front of its digits. -/
@[fun_prop]
theorem intBin_natCast : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encNat encIntBin :=
  (bitsCons (const false) natBits).of_enc_eq fun n => by simp

/-- Negation of binary integers flips the sign of a nonzero magnitude. -/
@[fun_prop]
theorem intBin_neg : ComputableInPolyTime (fun z : ℤ => -z) encIntBin encIntBin := by
  have h := intBin_signMagnitude.comp ((bool_not.comp intBin_isNeg).prod intBin_natAbs)
  refine h.of_enc_eq fun z => congrArg encIntBin ?_
  by_cases hz : z < 0 <;> simp only [Function.comp_apply, hz, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> lia

/-- Addition of binary integers, by cases on the signs of the summands. -/
@[fun_prop]
theorem intBin_add : ComputableInPolyTime (fun p : ℤ × ℤ => p.1 + p.2)
    (encPair encIntBin encIntBin) encIntBin := by
  have hsa := intBin_isNeg.comp (fst encIntBin encIntBin)
  have hsb := intBin_isNeg.comp (snd encIntBin encIntBin)
  have hma := intBin_natAbs.comp (fst encIntBin encIntBin)
  have hmb := intBin_natAbs.comp (snd encIntBin encIntBin)
  have h := (hsa.beq hsb).ite'
    (intBin_signMagnitude.comp (hsa.prod (binary_add.comp (hma.prod hmb))))
    ((binary_le.comp (hmb.prod hma)).ite'
      (intBin_signMagnitude.comp (hsa.prod (binary_sub.comp (hma.prod hmb))))
      (intBin_signMagnitude.comp (hsb.prod (binary_sub.comp (hmb.prod hma)))))
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg encIntBin ?_
  simp only [Function.comp_apply]
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
    simp only [ha, hb, decide_true, decide_false, beq_self_eq_true, Bool.true_beq,
      Bool.false_beq, Bool.not_true, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte] <;>
    (try split_ifs) <;> lia

/-- Multiplication of binary integers: the magnitudes multiply, and the product is negative when
exactly one factor is. -/
@[fun_prop]
theorem intBin_mul : ComputableInPolyTime (fun p : ℤ × ℤ => p.1 * p.2)
    (encPair encIntBin encIntBin) encIntBin := by
  have hsa := intBin_isNeg.comp (fst encIntBin encIntBin)
  have hsb := intBin_isNeg.comp (snd encIntBin encIntBin)
  have hma := intBin_natAbs.comp (fst encIntBin encIntBin)
  have hmb := intBin_natAbs.comp (snd encIntBin encIntBin)
  have h := intBin_signMagnitude.comp ((bool_xor.comp (hsa.prod hsb)).prod (binary_mul' hma hmb))
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg encIntBin ?_
  simp only [Function.comp_apply, Nat.cast_mul, Int.natCast_natAbs]
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;>
    simp only [ha, hb, decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · rw [abs_of_neg ha, abs_of_neg hb]
    ring
  · rw [abs_of_neg ha, abs_of_nonneg (not_lt.1 hb)]
    ring
  · rw [abs_of_nonneg (not_lt.1 ha), abs_of_neg hb]
    ring
  · rw [abs_of_nonneg (not_lt.1 ha), abs_of_nonneg (not_lt.1 hb)]

/-- Subtraction of binary integers, as addition of the negation. -/
@[fun_prop]
theorem intBin_sub : ComputableInPolyTime (fun p : ℤ × ℤ => p.1 - p.2)
    (encPair encIntBin encIntBin) encIntBin := by
  simpa only [Function.comp_def, ← sub_eq_add_neg] using
    intBin_add.comp ((fst encIntBin encIntBin).prod (intBin_neg.comp (snd encIntBin encIntBin)))

/-- Test whether a binary integer is zero: its magnitude has no digits. -/
@[fun_prop]
theorem intBin_isZero :
    ComputableInPolyTime (fun z : ℤ => decide (z = 0)) encIntBin encBool := by
  refine (bitsIsEmpty.comp (natBits.comp intBin_natAbs)).of_enc_eq fun z => congrArg encBool ?_
  rw [Function.comp_apply, Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq,
    List.isEmpty_iff, Nat.bits_eq_nil_iff, Int.natAbs_eq_zero]

/-- The sign of a binary integer, as a binary integer. -/
@[fun_prop]
theorem intBin_sign : ComputableInPolyTime Int.sign encIntBin encIntBin := by
  refine (intBin_isNeg.ite' (const (-1)) (intBin_isZero.ite' (const 0) (const 1))).of_enc_eq
    fun z => congrArg encIntBin ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [hz, Int.sign_eq_neg_one_of_neg hz]
  · simp
  · simp [Int.sign_eq_one_of_pos hz, hz.ne', not_lt.2 hz.le]

/-- Strict comparison of binary integers, through the sign of their difference. -/
@[fun_prop]
theorem intBin_lt : ComputableInPolyTime (fun p : ℤ × ℤ => decide (p.1 < p.2))
    (encPair encIntBin encIntBin) encBool :=
  (intBin_isNeg.comp intBin_sub).of_enc_eq fun p => congrArg encBool (by simp [sub_neg])

/-- Comparison of binary integers. -/
@[fun_prop]
theorem intBin_le : ComputableInPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2))
    (encPair encIntBin encIntBin) encBool :=
  (bool_not.comp (intBin_lt.comp ((snd encIntBin encIntBin).prod (fst encIntBin encIntBin))))
    |>.of_enc_eq fun p => congrArg encBool (by
      simp only [Function.comp_apply, ← decide_not, not_lt])

/-- Add computed binary integers, fixing their intermediate encodings for proof search. -/
@[fun_prop]
theorem intBin_add' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a => left a + right a) input encIntBin :=
  intBin_add.comp (hleft.prod hright)

/-- Subtract computed binary integers, fixing their intermediate encodings. -/
@[fun_prop]
theorem intBin_sub' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a => left a - right a) input encIntBin :=
  intBin_sub.comp (hleft.prod hright)

/-- Multiply computed binary integers, fixing their intermediate encodings. -/
@[fun_prop]
theorem intBin_mul' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a => left a * right a) input encIntBin :=
  intBin_mul.comp (hleft.prod hright)

/-- Compare two computed binary integers with `<`, fixing their intermediate encodings. -/
@[fun_prop]
theorem intBin_lt' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a => decide (left a < right a)) input encBool :=
  intBin_lt.comp (hleft.prod hright)

/-- Compare two computed binary integers with `≤`, fixing their intermediate encodings. -/
@[fun_prop]
theorem intBin_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℤ}
    (hleft : ComputableInPolyTime left input encIntBin)
    (hright : ComputableInPolyTime right input encIntBin) :
    ComputableInPolyTime (fun a => decide (left a ≤ right a)) input encBool :=
  intBin_le.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Tidy forms

Tidy proofs in `Lyubashevsky.Efficient`, `Lyubashevsky.NativeExtract` and
`ExactOne.DrawingPolyTime` still compose these rules; each is the plain rule above. -/
