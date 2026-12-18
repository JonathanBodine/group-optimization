/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-! # Direct plain list lookup and first occurrence

Unary dropping uses the existing full-prefix fold and the codec's bare tail machine.
Fixed-default lookup uses the bare head machine, without an inhabitedness assumption.
First occurrence uses the original credited Boolean/counter fold.
-/

public section
namespace Turing.MultiTapeTM.ComputableInPolyTime
open Cslib
variable {α : Type} {encA : α ↪ List Bool}

private theorem headPlain {encL : List α ↪ List Bool} [ListEncoding encA encL] (d : α) :
    ComputableInPolyTime (fun l : List α => l.headD d) encL encA := by
  exact (ListEncoding.headD (enc₁ := encA) (enc := encL) d).computableInPolyTime

/-- Drop a unary number of elements, retaining arbitrary sized list encodings. -/
theorem dropUnary {encL : List α ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.drop p.2)
      (encPair encL encUnary) encL := by
  have heq (l : List α) (n : ℕ) :
      (List.replicate n true).foldl (fun acc _ => acc.tail) l = l.drop n := by
    simp [List.foldl_const, List.tail_iterate]
  have h := foldl' (encA := encBool) (encL := encBits)
    (list := fun p : List α × ℕ => List.replicate p.2 true) (step := fun acc _ => acc.tail)
    ((of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp (snd encL encUnary))
    (fst encL encUnary) ((tail (encA := encA) (encL := encL)).comp (fst encL encBool))
    (B := fun p => (encPair encL encUnary p).length) .self (fun p i _ => by
      rw [List.take_replicate, heq]
      have := SizedListEncoding.length_drop_le (encA := encA) (encL := encL) p.1 (min i p.2)
      simp only [length_encPair]
      omega)
  simpa only [heq] using h

/-- Lookup with an explicit default and unary index, in any sized list encoding. -/
@[fun_prop]
theorem listGetD {encL : List α ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] (d : α) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1.getD p.2 d)
      (encPair encL encUnary) encA := by
  simpa only [Function.comp_def, List.headD_eq_head?_getD, List.head?_drop,
    List.getD_eq_getElem?_getD] using (headPlain d).comp (dropUnary (encA := encA))

end Turing.MultiTapeTM.ComputableInPolyTime
