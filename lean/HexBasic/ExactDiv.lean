/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Init.Grind.Ring.Field

public section

/-!
Shared exact scalar division.

The executable operations reuse the coefficient type's existing `/` and make
division by zero deterministic. Algebraic correctness is isolated in
`ExactDivLaws`; computational consumers need only the operations, while proof
consumers opt into the law package.

This module is coefficient-independent: it fixes the contract and the
cancellation lemmas that hold for every carrier, leaving carrier-specific
operations and instances (dense polynomials, matrices) to their consumers.

Nothing here shadows a Mathlib root name, and that is deliberate. `HexBasic`
sits below the whole graph, so a declaration `Hex.foo` added here is in scope
for every `Hex*Mathlib` file wherever `open Hex` is in effect, and a bare `foo`
in that scope is an ambiguous term when Mathlib also defines `_root_.foo`.
That rules out hosting the binary-power helpers here: `Hex.mul_pow`,
`Hex.pow_mul`, and `Hex.pow_ne_zero` all collide that way, and
`HexGFqMathlib/Primitivity.lean` is a live site. They stay with their
Brown-recurrence consumer in `HexResultant/ExactDiv.lean`, along with `powNat`
and `divExp`, which nothing below `hex-resultant` needs.
-/
namespace Hex

universe u

/-- A quotient operation is exact when multiplication by every nonzero right
factor can be undone by division by that factor. -/
class ExactDivLaws (R : Type u) [Zero R] [Mul R] [Div R] : Prop where
  /-- Right multiplication followed by division by a nonzero factor cancels. -/
  mul_div_cancel_right : ∀ a b : R, b ≠ 0 → (a * b) / b = a

namespace ExactDivLaws

variable {R : Type u}

/-- Exact division and commutative-ring laws rule out nonzero products
vanishing. -/
theorem mul_ne_zero [Lean.Grind.CommRing R] [Div R] [ExactDivLaws R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hzero
  have hdiv := congrArg (fun x : R => x / b) hzero
  have hzdiv : (0 : R) / b = 0 := by
    simpa [Lean.Grind.Semiring.zero_mul] using
      (ExactDivLaws.mul_div_cancel_right (0 : R) b hb)
  rw [ExactDivLaws.mul_div_cancel_right a b hb, hzdiv] at hdiv
  exact ha hdiv

end ExactDivLaws

variable {R : Type u}

/-- A nonzero element witnesses that a lightweight ring is nontrivial. -/
theorem one_ne_zero_of_nonzero {S : Type u} [Lean.Grind.CommRing S]
    {a : S} (ha : a ≠ 0) : (1 : S) ≠ 0 := by
  intro hone
  apply ha
  calc
    a = a * 1 := (Lean.Grind.Semiring.mul_one _).symm
    _ = a * 0 := by rw [hone]
    _ = 0 := Lean.Grind.Semiring.mul_zero _

end Hex
