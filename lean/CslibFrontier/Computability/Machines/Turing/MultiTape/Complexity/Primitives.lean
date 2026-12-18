/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.UnaryMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.WordEquality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import Mathlib.Tactic.FinCases

/-!
# Basic functions with bounds of given degrees

Functions on unary numbers and integers, in linear time and space, and equality tests, in quadratic
time and space.

## Main definitions

* `Turing.MultiTapeTM.encUnary`: natural numbers in unary.
* `Turing.MultiTapeTM.encIntUnary`: integers in unary, as a sign bit followed by a unary
  magnitude.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInDegree.eq`: equality, for any encoding.
* successor, predecessor and zero test in unary, and adding one or subtracting one on unary
  integers.
-/

namespace Turing.MultiTapeTM

/-! ### Unary numbers -/

namespace ComputableTidilyInDegree

public theorem unary_succ : ComputableTidilyInDegree (· + 1) encUnary encUnary 1 1 :=
  .of_linear (.of_cons_true fun n => by simp [List.replicate_succ])

public theorem unary_pred : ComputableTidilyInDegree (· - 1) encUnary encUnary 1 1 :=
  .of_linear (.of_tail fun n => by cases n <;> simp [List.replicate_succ])

public theorem unary_isZero :
    ComputableTidilyInDegree (fun n => decide (n = 0)) encUnary encBool 1 1 :=
  .of_linear (.of_isEmpty fun n => by cases n <;> simp [List.replicate_succ])

end ComputableTidilyInDegree

/-! ### Integers -/

/-! ### Equality -/

namespace ComputableTidilyInDegree

/-- A step of comparing words. -/
public theorem eqWordsStep : ComputableTidilyInDegree (fun q : (List Bool × Bool) × Bool =>
    EqWords.step q.1 q.2) (encPair (encPair encBits encBool) encBool) (encPair encBits encBool)
    1 1 := by
  -- the rest of the second word, and the facts it is compared by
  have hq := fst (encPair encBits encBool) encBool
  have hrest := hq.fst'
  have hlast := ((headD (enc₁ := encBool) false).comp hrest).pair
    (snd (encPair encBits encBool) encBool) (enc := encPair encBool encBool)
  have hfacts := hq.snd'.prod (((isEmpty (enc₁ := encBool)).comp hrest).prod hlast)
  exact (((tail (enc₁ := encBool)).comp hrest).prod
    ((of_finite (encIn := encPair encBool (encPair encBool (encPair encBool encBool)))
      (encMid := encBool) fun t : Bool × Bool × Bool × Bool =>
        t.1 && !t.2.1 && (t.2.2.1 == t.2.2.2)).comp hfacts)).mono

/-- The result of comparing words, from the state after the last step. -/
public theorem eqWordsResult :
    ComputableTidilyInDegree (fun s : List Bool × Bool => s.2 && s.1.isEmpty)
      (encPair encBits encBool) encBool 1 0 :=
  ((of_finite (encIn := encPair encBool encBool) (encMid := encBool)
    fun t : Bool × Bool => t.1 && t.2).comp ((snd encBits encBool).prod
      ((isEmpty (enc₁ := encBool)).comp (fst encBits encBool)))).mono

/-- Equality of words. -/
public theorem eqWords :
    ComputableTidilyInDegree (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool 2 0 := by
  have hfold := ComputableTidilyInDegree.foldl' (encA := encBool) (encL := encBits)
    (encB := encPair encBits encBool) (fst encBits encBits)
    ((snd encBits encBits).prod (const true)) eqWordsStep
    (B := fun p => 2 * (encPair encBits encBits p).length + 2)
    ((DegreeBounded.self.smul 2).add_const 2)
    (fun p i hi => by
      rw [show ((p.1.take i).foldl EqWords.step (p.2, true)) =
        ((p.2.drop (p.1.take i).length), ((p.1.take i).foldl EqWords.step (p.2, true)).2) from
          Prod.ext (EqWords.foldl_fst _ _ _) rfl]
      simp only [encPair_apply, encBits_apply, encBool_apply, List.length_append, length_frame,
        List.length_drop, List.length_singleton]
      omega)
  have h : ComputableTidilyInDegree (_ ∘ _) _ encBool 2 0 := (eqWordsResult.comp hfold).mono
  convert h using 1
  funext p
  simpa using (EqWords.foldl_result p.1 p.2 true).symm

/-- Equality, for any encoding. -/
public theorem eq {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableTidilyInDegree (fun p : α × α => decide (p.1 = p.2)) (encPair enc enc) encBool
      2 0 := by
  have h : ComputableTidilyInDegree (_ ∘ _) _ encBool 2 0 := (eqWords.comp (of_eq
    (f := fun p : α × α => (enc p.1, enc p.2)) (encIn := encPair enc enc)
    (encMid := encPair encBits encBits) fun _ => rfl)).mono
  convert h using 1
  funext p
  simp [enc.injective.eq_iff]

end ComputableTidilyInDegree

end Turing.MultiTapeTM
