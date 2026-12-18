/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Karn Seth
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary word arithmetic and comparison

The word adder and its value law, and the highest-differing-bit characterization of strict
order are pure facts about least-significant-first binary words. They do not import a
computability calculus. The multiplication bit fold and its prefix-size laws are shared with
the direct and legacy resource proofs, retaining the original shift-and-add data.
-/

@[expose] public section
namespace Turing.MultiTapeTM
open NatSucc

namespace NatAdd

/-- The binary digits of `2 * n + b`, if they do not end in a zero. -/
lemma bits_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    (2 * n + b.toNat).bits = b :: n.bits := by
  rw [← Nat.bit_val]
  exact Nat.bits_append_bit n b h

/-- The carry of adding three digits. -/
def carry (a b c : Bool) : Bool := a && b || c && (a ^^ b)

/-- Adds the digits `l` and `r` with the carry `c`, least significant first; `r` is padded with
zeros. -/
def addBits : Bool → List Bool → List Bool → List Bool
  | c, [], r => incr c r
  | c, a :: l, r => (a ^^ (r.headD false ^^ c)) :: addBits (carry a (r.headD false) c) l r.tail

/-- Incrementing a canonical word represents addition of its incoming carry. -/
lemma incr_bits (c : Bool) (n : ℕ) : incr c n.bits = (n + c.toNat).bits := by
  cases c
  · simp [incr]
  · exact (bits_succ n).symm

/-- The word adder computes the sum of two natural numbers and an incoming carry. -/
lemma addBits_bits (c : Bool) (m n : ℕ) : addBits c m.bits n.bits = (m + n + c.toNat).bits := by
  induction m using Nat.binaryRec' generalizing c n with
  | zero => simp [addBits, incr_bits]
  | bit a m hm ih =>
    rw [Nat.bits_append_bit _ _ hm, addBits]
    induction n using Nat.binaryRec' with
    | zero =>
      have h := ih (carry a false c) 0
      rw [Nat.zero_bits] at h
      rw [Nat.zero_bits, List.headD_nil, List.tail_nil, h, Nat.bit_val,
        show 2 * m + a.toNat + 0 + c.toNat = 2 * (m + 0 + (carry a false c).toNat) +
          (a ^^ (false ^^ c)).toNat by cases a <;> cases c <;> simp [carry]; omega,
        bits_bit]
      cases a <;> cases c <;> simp_all [carry]
    | bit b n hn _ =>
      rw [Nat.bits_append_bit _ _ hn, List.headD_cons, List.tail_cons, ih, Nat.bit_val,
        Nat.bit_val, show 2 * m + a.toNat + (2 * n + b.toNat) + c.toNat =
          2 * (m + n + (carry a b c).toNat) + (a ^^ (b ^^ c)).toNat by
          cases a <;> cases b <;> cases c <;> simp [carry] <;> omega, bits_bit]
      cases a <;> cases b <;> cases c <;> simp_all [carry]

end NatAdd

/-! ### Binary multiplication fold

The existing NatMul word-fold data and laws are moved from CslibFrontier/Arith with Christian
Reitwiessner's source and proof bodies unchanged. Only these four previously module-private
names are exposed for shared direct and legacy resource proofs.
-/

namespace NatMul

/-- One round: add the shifted factor `s.2` to the product `s.1` if the digit `a` is `1`, and shift
the factor. -/
def mulStep (s : ℕ × ℕ) (a : Bool) : ℕ × ℕ := (if a then s.1 + s.2 else s.1, s.2 + s.2)

/-- The bit fold multiplies the shifted factor and adds the initial accumulator. -/
lemma foldl_mulStep (m acc sh : ℕ) : (m.bits.foldl mulStep (acc, sh)).1 = acc + m * sh := by
  induction m using Nat.binaryRec' generalizing acc sh with
  | zero => simp
  | bit a m hm ih =>
    rw [Nat.bits_append_bit _ _ hm, List.foldl_cons, mulStep, ih, Nat.bit_val]
    cases a <;> simp <;> ring

/-- Prefix accumulators and shifts are bounded by the number of processed binary digits. -/
lemma foldl_mulStep_le (l : List Bool) (acc sh : ℕ) :
    (l.foldl mulStep (acc, sh)).1 + sh ≤ acc + 2 ^ l.length * sh ∧
      (l.foldl mulStep (acc, sh)).2 = 2 ^ l.length * sh := by
  induction l generalizing acc sh with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := ih (if a then acc + sh else acc) (sh + sh)
    have h : (if a then acc + sh else acc) ≤ acc + sh := by split <;> omega
    simp only [List.foldl_cons, mulStep, List.length_cons, pow_succ] at h₁ h₂ ⊢
    refine ⟨?_, by rw [h₂]; ring⟩
    nlinarith

/-- A shifted numerical bound gives an additive bound on binary size. -/
lemma size_le_of_le {x n : ℕ} (i : ℕ) (h : x ≤ 2 ^ i * n) : x.size ≤ i + n.size :=
  Nat.size_le.2 (h.trans_lt (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self n) (Nat.two_pow_pos i)))

end NatMul

end Turing.MultiTapeTM
