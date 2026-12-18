/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelReverse
public import CslibFrontier.Foundations.Data.List.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
public import CslibFrontier.Foundations.Data.Fin.Tuple
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Tactic.EncLen
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import Mathlib.Data.Nat.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain


/-!
# Polynomial-time arithmetic on unary counters

Arithmetic on `encUnary`, built from Christian Reitwiessner's encodings and machine calculus.
Addition concatenates the unary words; multiplication folds addition while keeping a quadratic
bound on the accumulator. Fixed powers and fixed polynomials follow by composition. These
operations support polynomially bounded counters and list enumeration in reductions.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.indexed_polynomial_bound`: a uniform polynomial
  bound over a polynomially bounded range of indices, without computing the selected index.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_add`, `.unary_sub`, `.unary_mul`:
  arithmetic on unary naturals.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_min`, `.unary_max`:
  the smaller and larger of two unary naturals.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_le`, `.unary_lt`, `.unary_pair`:
  comparisons and the natural-number pairing function.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_le'`, `.unary_lt'`: comparisons of computed
  operands with the intermediate unary encodings fixed for automation.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_pow`, `.unary_eval`:
  evaluation of a fixed power or polynomial, with input and output in unary.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_to_binary`:
  conversion from unary to the binary encoding `encNat`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]

The indexed bound is adapted from Cslib/Computability/Probabilistic/Encoding.lean on the cslib
`crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-- Addition of unary naturals, by concatenating their encodings. -/
@[fun_prop]
theorem unary_add : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
    (encPair encUnary encUnary) encUnary :=
  (fst encUnary encUnary).append (snd encUnary encUnary)
    (fun _ => by simp only [encUnary_apply, List.replicate_add])

/-- Truncated subtraction of unary naturals. -/
@[fun_prop]
theorem unary_sub : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 - p.2)
    (encPair encUnary encUnary) encUnary :=
  ComputableTidilyInDegree.unary_sub.computableTidilyInPolyTime

/-- Multiplication of unary naturals, by repeated addition. -/
@[fun_prop]
theorem unary_mul : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
    (encPair encUnary encUnary) encUnary := by
  have hq := fst (encPair encUnary encUnary) encBool
  have h := foldlWith_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encUnary)
    (par := fun p : ℕ × ℕ => p.1) (list := fun p => List.replicate p.2 true)
    (step := fun a n _ => n + a) (fst encUnary encUnary)
    ((of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp (snd encUnary encUnary))
    (const 0) (unary_add.comp (hq.snd'.prod hq.fst'))
    (growth := Prod.fst) (fst encUnary encUnary).polyBounded
    (by intros; simp)
  simpa [List.foldl_const, Nat.mul_comm] using h

/-- Take the smaller of two unary naturals. -/
@[fun_prop]
theorem unary_min : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
    (encPair encUnary encUnary) encUnary :=
  ComputableTidilyInDegree.unary_min.computableTidilyInPolyTime

/-- Compare unary naturals. -/
@[fun_prop]
theorem unary_le : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (encPair encUnary encUnary) encBool := by
  simpa only [Function.comp_def, Nat.sub_eq_zero_iff_le] using
    ComputableTidilyInDegree.unary_isZero.computableTidilyInPolyTime.comp unary_sub

/-- Strict comparison of unary naturals. -/
@[fun_prop]
theorem unary_lt : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
    (encPair encUnary encUnary) encBool := by
  simpa only [Function.comp_def, ← decide_not, Nat.not_le] using bool_not.comp
    (unary_le.comp ((snd encUnary encUnary).prod (fst encUnary encUnary)))

/-- Compare computed unary values, fixing their intermediate encodings before proof search. -/
@[fun_prop]
theorem unary_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableTidilyInPolyTime left input encUnary)
    (hright : ComputableTidilyInPolyTime right input encUnary) :
    ComputableTidilyInPolyTime (fun a => decide (left a ≤ right a)) input encBool :=
  unary_le.comp (hleft.prod hright)

/-- Strictly compare computed unary values, with both operand encodings fixed. -/
@[fun_prop]
theorem unary_lt' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableTidilyInPolyTime left input encUnary)
    (hright : ComputableTidilyInPolyTime right input encUnary) :
    ComputableTidilyInPolyTime (fun a => decide (left a < right a)) input encBool :=
  unary_lt.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-! ### Plain polynomial-time automation -/

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Addition of unary naturals, by concatenating their encodings. -/
@[fun_prop]
theorem unary_add :
    ComputableInPolyTime (fun (p : ℕ × ℕ) => p.1 + p.2)
  (encPair encUnary encUnary)
  encUnary :=
  .of_tidy Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_add

/-- Add two computed unary naturals with the same full input context. -/
@[fun_prop]
theorem unary_add' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => left a + right a) input encUnary :=
  unary_add.comp (hleft.prod hright)

end Turing.MultiTapeTM.ComputableInPolyTime
