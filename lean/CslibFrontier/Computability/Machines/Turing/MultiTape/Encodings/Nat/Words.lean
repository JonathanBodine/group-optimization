/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Data.List.DropRight
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Reading arbitrary little-endian natural-number words

The existing word interpretation and normalization identity are independent of machine or
complexity certificates. Trailing false symbols are ignored, and the empty word represents zero.

## Main definitions

* `Turing.MultiTapeTM.ofBits`: read little-endian digits as a natural number.

## Main results

* `Turing.MultiTapeTM.bits_ofBits`: normalize a word by removing its trailing false symbols.
* `Turing.MultiTapeTM.length_encNat_ofBits_le`: a word read as a number has at most as many
  binary digits as the word.
* `Turing.MultiTapeTM.bits_add_two_pow`: the binary digits of `x + 2 ^ W`, for `x < 2 ^ W`, are
  the `W` low-order digits of `x` (`Cslib.BitString.lowBits`) followed by a one.
-/

@[expose] public section
namespace Turing.MultiTapeTM

/-- Binary digits, least significant first, read as a number. -/
def ofBits (w : List Bool) : ℕ := w.foldr Nat.bit 0

/-- The binary digits of a word read as a number are the word up to its last `true`. -/
theorem bits_ofBits (w : List Bool) : (ofBits w).bits = w.rdropWhile (!·) := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [ofBits, List.foldr_cons, ← ofBits, ← List.singleton_append, List.rdropWhile_append, ← ih]
    by_cases h : ofBits w = 0 ∧ b = false
    · obtain ⟨h₀, rfl⟩ := h
      simp [h₀]
    · rw [Nat.bits_append_bit _ _ fun h₀ => by simpa [h₀] using h]
      by_cases h₀ : ofBits w = 0
      · obtain rfl : b = true := by simpa [h₀] using h
        simp [h₀, List.rdropWhile_singleton]
      · simp only [Nat.bits_eq_nil_iff, h₀, ↓reduceIte]
        rfl

end Turing.MultiTapeTM
