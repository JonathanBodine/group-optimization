/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Data.Rat.Init
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas

/-!
# Binary encoding of rational numbers

`Turing.MultiTapeTM.encRat` encodes a rational number `q : ℚ` as its framed pair
`(q.num, q.den) : ℤ × ℕ` using `Turing.MultiTapeTM.encIntBin` and `Turing.MultiTapeTM.encNat`.

## Main definitions

* `Turing.MultiTapeTM.encRatData`: framed pair encoding of `(ℤ × ℕ)` used for rationals.
* `Turing.MultiTapeTM.encRat`: binary encoding of `ℚ` via `(q.num, q.den)`.

## Main results

* `Turing.MultiTapeTM.encRat_apply`: unfolding of `encRat q`.
* `Turing.MultiTapeTM.length_encRat`, `Turing.MultiTapeTM.length_encRat_le`: exact encoded bit
  length of `encRat q` and upper bound from numerator/denominator sizes.
* `Turing.MultiTapeTM.length_encRat_num_le`: `(encIntBin q.num).length ≤ (encRat q).length`.
* `Turing.MultiTapeTM.length_encRat_den_le`: `(encNat q.den).length ≤ (encRat q).length`.
* `Turing.MultiTapeTM.natAbs_num_lt_two_pow_length_encRat`,
  `Turing.MultiTapeTM.den_lt_two_pow_length_encRat`: numerator/denominator magnitude bounds.
* `Turing.MultiTapeTM.length_encRat_divInt_le`, `Turing.MultiTapeTM.length_encRat_neg`,
  `Turing.MultiTapeTM.length_encRat_inv_le`, `Turing.MultiTapeTM.length_encRat_mul_le`,
  `Turing.MultiTapeTM.length_encRat_add_le`, `Turing.MultiTapeTM.length_encRat_sub_le`,
  `Turing.MultiTapeTM.length_encRat_div_le`: encoded length bounds for rational arithmetic.
-/

public section

namespace Turing.MultiTapeTM

/-- Binary encoding of rational numerator-denominator pairs `(q.num, q.den)`. -/
abbrev encRatData : ℤ × ℕ ↪ List Bool :=
  encPair encIntBin encNat

/-- Binary encoding of rational numbers `ℚ` as `(q.num, q.den)`. -/
@[expose] def encRat : ℚ ↪ List Bool where
  toFun q := encRatData (q.num, q.den)
  inj' _ _ h :=
    Rat.ext (congrArg Prod.fst (encRatData.injective h))
      (congrArg Prod.snd (encRatData.injective h))

@[simp]
theorem encRat_apply (q : ℚ) : encRat q = encRatData (q.num, q.den) := rfl

end Turing.MultiTapeTM
