/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.UnaryMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Append

/-!
# Direct plain list primitives

Finite-state word transducers implement unary successor and append a framed element to a list.
Their machine clocks are linear and use no work tapes. The proofs do not invoke a tidy
computability calculus.
-/

@[expose] public section

namespace Turing.MultiTapeTM

open Cslib Internal.Unary

private theorem ofTransducer {Q : Type} [Finite Q] (τ : Transducer Bool Q)
    {α β : Type*} {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β}
    (hf : ∀ a, output (f a) = τ.run τ.q₀ (input a)) :
    ComputableInPolyTime f input output := by
  refine ⟨fun n => 2 * n + 3, fun _ => 0, by fun_prop, by fun_prop,
    0, _, inferInstance, τ.toTM, fun a => ?_⟩
  rw [hf a]
  exact τ.computesInTimeAndSpace_toTM (input a)

private theorem appendEncoded {γ α β δ : Type*} {input : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {output : δ ↪ List Bool}
    {left : γ → α} {right : γ → β} {result : γ → δ}
    (hleft : ComputableInPolyTime left input encA)
    (hright : ComputableInPolyTime right input encB)
    (hout : ∀ x, output (result x) = encA (left x) ++ encB (right x)) :
    ComputableInPolyTime result input output := by
  obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.polyTime hleft
  obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.polyTime hright
  let bound := fun n => c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ + 2 * max k₁ k₂
  have hb : PolynomiallyBounded bound := by dsimp [bound]; fun_prop
  refine ⟨bound, bound, hb, hb, max k₁ k₂, S₁ ⊕ S₂, inferInstance,
    appendTM tm₁ tm₂, fun x => ?_⟩
  rw [hout x]
  exact (((h₁ x).append (h₂ x)).mono (Nat.le_add_right _ _) le_rfl).computesInTimeAndSpace

private def snocTransducer : Transducer Bool (Option Bool) where
  q₀ := none
  step
    | none, true => (some false, [])
    | none, false => (some true, [])
    | some false, bit => (none, [bit])
    | some true, bit => (some true, [true, bit])
  final _ := [false]
  length_step_le q bit := by
    cases q with
    | none => cases bit <;> simp
    | some q => cases q <;> simp
  length_final_le _ := by decide

private theorem snocRunTail (word : List Bool) :
    snocTransducer.run (some true) word = frame word := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    change [true, bit] ++ snocTransducer.run (some true) word = true :: bit :: frame word
    rw [ih]
    rfl

private theorem snocRun (left right : List Bool) :
    snocTransducer.run none (frame left ++ right) = left ++ frame right := by
  induction left with
  | nil =>
    change snocTransducer.run (some true) right = frame right
    exact snocRunTail right
  | cons bit left ih =>
    change [bit] ++ snocTransducer.run none (frame left ++ right) =
      (bit :: left) ++ frame right
    rw [ih]
    rfl

private abbrev RangeState := ℕ × List ℕ

private abbrev rangeEncoding : RangeState ↪ List Bool :=
  encPair encUnary (encList encUnary)

private def rangeStep (state : RangeState) (_ : Bool) : RangeState :=
  (state.1 + 1, state.2 ++ [state.1])

private theorem rangeFold (n : ℕ) :
    (List.replicate n true).foldl rangeStep (0, []) = (n, List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, rangeStep, List.range_succ]

private theorem rangeEncodingSize (n : ℕ) :
    (encList encUnary (List.range n)).length = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    change ((List.range n ++ [n]).flatMap (frame ∘ encUnary)).length = (n + 1) * (n + 1)
    rw [List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, Function.comp_apply, List.append_nil]
    change (encList encUnary (List.range n)).length + (frame (encUnary n)).length =
      (n + 1) * (n + 1)
    rw [ih, length_frame]
    simp only [encUnary_apply, List.length_replicate]
    nlinarith

private theorem rangeStateSize (n : ℕ) :
    (rangeEncoding (n, List.range n)).length = 2 * n + 1 + n * n := by
  change (encPair encUnary (encList encUnary) (n, List.range n)).length = _
  rw [length_encPair]
  simp only [encUnary_apply, List.length_replicate, rangeEncodingSize]

private def rangeOutputBound (n : ℕ) : ℕ := n * (2 * n + 1)

namespace ComputableInPolyTime

/-- Unary successor is a direct finite-state transduction, including the empty word for zero. -/
@[fun_prop]
theorem unary_succ : ComputableInPolyTime (· + 1) encUnary encUnary := by
  apply ofTransducer unarySuccTransducer
  intro n
  change List.replicate (n + 1) true =
    unarySuccTransducer.run true (List.replicate n true)
  rw [(unarySuccRun _).1]
  simp only [List.replicate_succ]

/-- Append one element to a framed list, for an arbitrary fixed element encoding. -/
@[fun_prop]
theorem snoc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α => p.1 ++ [p.2])
      (encPair (encList enc) enc) (encList enc) := by
  apply ofTransducer snocTransducer
  intro p
  change encList enc (p.1 ++ [p.2]) =
    snocTransducer.run none (Turing.MultiTapeTM.frame (encList enc p.1) ++ enc p.2)
  rw [snocRun]
  change ((p.1 ++ [p.2]).flatMap (Turing.MultiTapeTM.frame ∘ enc)) =
    p.1.flatMap (Turing.MultiTapeTM.frame ∘ enc) ++ Turing.MultiTapeTM.frame (enc p.2)
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    Function.comp_apply, List.append_nil]

/-- Prepend a computed bit to a computed word, retaining both input certificates. -/
@[fun_prop]
theorem bitsCons {γ : Type} {input : γ ↪ List Bool} {head : γ → Bool}
    {tail : γ → List Bool} (hhead : ComputableInPolyTime head input encBool)
    (htail : ComputableInPolyTime tail input encBits) :
    ComputableInPolyTime (fun x => head x :: tail x) input encBits :=
  appendEncoded hhead htail fun _ => rfl

/-- Reverse arbitrary bit strings with the direct prefix-bounded fold. -/
@[fun_prop]
theorem bitsReverse : ComputableInPolyTime List.reverse encBits encBits := by
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encBits)
    (list := id) (init := fun _ => []) (step := fun reversed bit => bit :: reversed)
    id' (const []) (bitsCons (snd encBits encBool) (fst encBits encBool))
    (B := fun word => word.length) (by
      apply PolyBounded.of_forall_le 1 1
      intro word
      simp only [encBits_apply, Nat.pow_one, Nat.one_mul]
      omega) (by
      intro word i _
      rw [List.foldl_flip_cons_eq_append']
      simp only [encBits_apply, List.length_append, List.length_reverse,
        List.length_take, List.length_nil, Nat.add_zero]
      exact Nat.min_le_right _ _)
  simpa only [List.foldl_flip_cons_eq_append', List.append_nil, id_eq] using hfold

/-- Drop one symbol of an arbitrary word, reusing the existing word-codec machine. -/
@[fun_prop]
theorem bitsTail : ComputableInPolyTime List.tail encBits encBits := by
  exact (ListEncoding.tail (enc₁ := encBool) (enc := encBits)).computableInPolyTime

/-- Test whether the complete raw word is empty, with the Boolean result encoding fixed. -/
@[fun_prop]
theorem bitsIsEmpty : ComputableInPolyTime List.isEmpty encBits encBool := by
  exact (ListEncoding.isEmpty (enc₁ := encBool) (enc := encBits)).computableInPolyTime

/-- Drop the head of a list in any list encoding, reusing the encoding's linear-time machine. -/
@[fun_prop]
theorem tail {α : Type} {encA : α ↪ List Bool} {encL : List α ↪ List Bool}
    [ListEncoding encA encL] : ComputableInPolyTime (List.tail (α := α)) encL encL := by
  exact (ListEncoding.tail (enc₁ := encA) (enc := encL)).computableInPolyTime

private theorem rangeStepCertificate :
    ComputableInPolyTime (fun p : RangeState × Bool => rangeStep p.1 p.2)
      (encPair rangeEncoding encBool) rangeEncoding := by
  have hstate := fst rangeEncoding encBool
  exact (unary_succ.comp hstate.fst').prod
    ((snoc encUnary).comp (hstate.snd'.prod hstate.fst'))

/-- Enumerate all naturals below a unary bound. Both the bound and each list element remain
unary; the reachable framed output has quadratic length. -/
@[fun_prop]
theorem range : ComputableInPolyTime List.range encUnary (encList encUnary) := by
  have hlist : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    of_eq fun _ => rfl
  have hbound : PolyBounded (fun n => (encUnary n).length)
      (fun n => 2 * n + 1 + rangeOutputBound n) := by
    apply PolyBounded.of_forall_le 8 2
    intro n
    simp only [encUnary_apply, List.length_replicate]
    dsimp [rangeOutputBound]
    nlinarith
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := rangeEncoding)
    (list := fun n : ℕ => List.replicate n true) (init := fun _ => (0, [])) (step := rangeStep)
    hlist (const (0, [])) rangeStepCertificate hbound (by
      intro n i _
      rw [List.take_replicate, rangeFold, rangeStateSize]
      have hk := Nat.min_le_right i n
      have hsq := Nat.mul_le_mul hk hk
      dsimp [rangeOutputBound]
      nlinarith)
  simpa only [Function.comp_def, rangeFold] using (snd encUnary (encList encUnary)).comp hfold

end ComputableInPolyTime
end Turing.MultiTapeTM
