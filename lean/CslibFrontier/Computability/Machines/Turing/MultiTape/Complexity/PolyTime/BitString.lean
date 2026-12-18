/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-time bit-list operations

Raw bit strings and framed lists share the list and iteration calculus. Captured traversals,
Boolean folds, pointwise operations, majority and selected mask sums have compositional
certificates. Runtime dimensions are computed in unary. Enumeration additionally requires a
polynomial bound on the complete encoded output. The operations are total on empty and short lists.

## Main results

* `Turing.MultiTapeTM.ofBits_reverse`: agreement of the two binary-word conventions.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsBinaryValue`: binary-valued word decoding.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsLow`: fixed-width low-order binary digits.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsToList`, `.listToBits`: encoding conversion.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsFlatten`: concatenate computed raw words.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.flatMapToBitsWithInput`: concatenate captured
  words over a framed list.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsFrame`, `.bitsPadWord`: self-delimiting
  framing and bounded padding, including arbitrary encoded inputs and overlong words.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsGetElem?`: optional lookup in raw bits.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.mapToBitsWithInput`, `.bitsFilterWithInput`,
  `.bitsAnyWithInput`, `.bitsFoldlWithInput`, `.bitsZipWithInput`, and
  `Turing.MultiTapeTM.ComputableInPolyTime.bitsAllWithInput`: compositional bit operations.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsStrictMajority`, `.bitsSingle`, `.bitsSingles`,
  `.bitsXorSelected`, `.bitsXorWithInput`: finite-mask algorithms.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsCountPWithInput`,
  `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsCountWithInput`: unary counts under captured
  predicates or computed labels.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsNonpositiveMarginWithInput`: compare the
  correct-vote count with the word length.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsEnumList`: output-bounded enumeration.
* `Turing.MultiTapeTM.ComputableInPolyTime.bitsEnumList_of_polyBounded`: enumeration of the words
  of a computed length `ℓ` when `2 ^ ℓ` is polynomially bounded.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsBoundedBinaryValue`: capped binary decoding
  to unary, with every intermediate accumulator bounded by the supplied cap.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsReplicate`: repeat a fixed bit.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsWordLt`: lexicographic word comparison.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsRowWithInput`: read one fixed-width row.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsRowsWithInput`: read a runtime number of rows.

## References

Adapted from Computability/Probabilistic/BitString.lean and
Computability/Probabilistic/UniformNat.lean and
Crypto/Computational/GoldreichLevin/WordDecoder.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the tidy machine calculus.
-/

public section

namespace Turing.MultiTapeTM

namespace ComputableTidilyInPolyTime

/-- Convert a raw bit string to the framed list encoding. -/
@[fun_prop]
theorem bitsToList : ComputableTidilyInPolyTime (fun l => l) encBits (encList encBool) := by
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits)
    (step := fun acc bit => acc ++ [bit]) (init := fun _ => [])
    (id' (encIn := encBits)) (const [])
    (show ComputableTidilyInPolyTime (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encPair (encList encBool) encBool) (encList encBool) by fun_prop)
    (growth := 3) (fun _ _ => by simp)
  simpa only [List.foldl_append_eq_append, List.nil_append, List.flatten_eq_flatMap,
    List.flatMap_map, id_eq, List.flatMap_singleton'] using h

/-- Remove the framing from a list of bits. -/
@[fun_prop]
theorem listToBits : ComputableTidilyInPolyTime (fun l => l) (encList encBool) encBits :=
  ComputableInPolyTime.listToBits.tidy

variable {α : Type} {input : α ↪ List Bool}

end ComputableTidilyInPolyTime

end Turing.MultiTapeTM

/-! ### Plain polynomial-time automation -/
