/-
Copyright (c) 2026 Erik Demaine, Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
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
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD

/-!
# Polynomial-time list operations

List operations for the polynomial-time calculus, using Christian Reitwiessner's encodings,
degree-bounded operations and fold rules. Indices use `encUnary`: an index returned by `idxOf`
is at most the list length, irrespective of the encoding of its elements. In particular, looking
up a variable with a large binary label does not require a certificate as long as that label.

Predicate counts and Boolean scans use only `ListEncoding` and `SizedListEncoding`: reading the
list and bounding traversal suffice because the state is a unary counter or a Boolean. Raw bit
strings and framed lists are both instances. No output-list construction capability is needed;
counting folds a counter directly instead of constructing the matching sublist.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.filter`: filtering by a polytime predicate.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.cons`, `.listAppend`, `.map`, `.flatten`:
  constructing lists.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.cons'`, `.listAppend'`: composition rules
  that let `fun_prop` infer the element encoding from the result.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.mapWith`, `.flatMapWith`: constructing lists
  with a parameter; the input list may itself have polynomial encoded length.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.mapWithInput`, `.flatMapWithInput`,
  `.filterWithInput`, `.findWithInput`, `.anyWithInput`, `.allWithInput`:
  automation rules for traversals whose body also uses the original input.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.mapConst`, `.flatMapConst`, `.allConst`,
  `.anyConst`: traverse a fixed list without requiring an encoding of its elements.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.mapFilterConst`: select and map fixed parameters
  with computed guards and outputs, preserving list order and duplicates.
* `Turing.MultiTapeTM.ComputableInPolyTime.mapConst`, `.flatMapConst`, `.mapFilterConst`:
  plain certificates for fixed-list templates, without encoding the fixed parameters.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.filterWith`, `.findWith`: filtering or searching
  a polynomial-time list with a parameterized test.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.length`, `.range`, `.replicate`: unary lengths,
  ranges and lists of a computed length, charging each repeated value.
* `Turing.MultiTapeTM.ComputableInPolyTime.zipIdx`: number list entries with unary indices.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.zip`: pair entries of framed lists.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.anyWith`, `.allWith`: Boolean scans with a
  parameter, applied explicitly like the fold rules.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.countPWith`, `.anyWithEncoding`,
  `.allWithEncoding`: direct scans over readable, size-bounded list encodings.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.countPWithInput`, `.countWithInput`: count
  predicate matches or occurrences of a computed value.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.idxOf`: the first occurrence of an element.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.listGetD`: lookup by a unary index.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.listGetD_binary`: lookup by a binary index,
  which is capped at the length of the list.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.getElem?`: optional lookup in computed lists.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.listIsEmpty`, `.listIsEmpty'`, `.bitsIsEmpty`,
  `.head?`: inspect a list without a default element, with inference rules for framed and raw lists.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.listReverse`, `.listReverseWithInput`:
  reverse framed lists, charging the complete encoded size of every intermediate prefix.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.idxOfWithInput`, `.bitsGetDWithInput`:
  compositional rules for first-occurrence lookup and raw-bit access.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.bitsDropWithInput`, `.bitsTakeWithInput`:
  runtime bit-string slicing, with computed unary indices.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.takeUnary`, `.listTakeWithInput`,
  `.listDropWithInput`: slice framed lists at computed unary indices.
* `Turing.MultiTapeTM.bits_encList_polyTime`, `.trans_encList_polyTime`: convert between raw
  binary words and framed lists of encoded bits, also after an arbitrary binary embedding.
-/

public section

namespace Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {α β γ π : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encIn : γ ↪ List Bool} {encP : π ↪ List Bool}

/-- Prepend a computed bit to a raw bit string. -/
@[fun_prop]
theorem bitsCons {head : γ → Bool} {tail : γ → List Bool}
    (hhead : ComputableTidilyInPolyTime head encIn encBool)
    (htail : ComputableTidilyInPolyTime tail encIn encBits) :
    ComputableTidilyInPolyTime (fun x => head x :: tail x) encIn encBits :=
  hhead.append htail fun _ => rfl

/-- Read the head of any list encoding with a fixed fallback. -/
@[fun_prop]
theorem headD {encL : List α ↪ List Bool} [ListEncoding encA encL] (fallback : α) :
    ComputableTidilyInPolyTime (fun list => list.headD fallback) encL encA :=
  (ComputableTidilyInDegree.headD fallback).computableTidilyInPolyTime

/-- Read a computed framed list's head, inferring the element encoding from the list before
composing with a later field projection. -/
@[fun_prop]
theorem listHeadDWithInput {list : γ → List α} (fallback : α)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun a => (list a).headD fallback) encIn encA :=
  (headD fallback).comp hlist

/-- Drop the head of any list encoding. -/
@[fun_prop]
theorem tail {encL : List α ↪ List Bool} [ListEncoding encA encL] :
    ComputableTidilyInPolyTime (List.tail (α := α)) encL encL :=
  (ComputableTidilyInDegree.tail (enc₁ := encA)).computableTidilyInPolyTime

/-- Test emptiness without decoding a list element or requiring a default value. -/
@[fun_prop]
theorem listIsEmpty {encL : List α ↪ List Bool} [ListEncoding encA encL] :
    ComputableTidilyInPolyTime (List.isEmpty (α := α)) encL encBool :=
  of_linear (ListEncoding.isEmpty (enc₁ := encA) (enc := encL))

/-- Test a raw bit string's emptiness using the standard Boolean element encoding. -/
@[fun_prop]
theorem bitsIsEmpty : ComputableTidilyInPolyTime (List.isEmpty (α := Bool)) encBits encBool :=
  listIsEmpty (encA := encBool)

/-- Drop the head of a framed list, determining its element encoding for automation. -/
@[fun_prop]
theorem listTail (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime (List.tail (α := α)) (encList enc) (encList enc) :=
  tail (encA := enc)

/-- Drop the first raw bit. The raw encoding fixes the otherwise undetermined element encoding. -/
@[fun_prop]
theorem bitsTail : ComputableTidilyInPolyTime List.tail encBits encBits := tail (encA := encBool)

/-- Reverse a raw bit string using an accumulator that grows by one bit per step. -/
@[fun_prop]
theorem bitsReverse : ComputableTidilyInPolyTime List.reverse encBits encBits :=
  ComputableInPolyTime.bitsReverse.tidy

/-- Prepending an element to a framed list is polynomial-time. -/
@[fun_prop]
theorem cons (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime (fun p : α × List α => p.1 :: p.2)
      (encPair enc (encList enc)) (encList enc) :=
  (ComputableTidilyInDegree.cons enc).computableTidilyInPolyTime

/-- Concatenating two framed lists is polynomial-time. -/
@[fun_prop]
theorem listAppend (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime (fun p : List α × List α => p.1 ++ p.2)
      (encPair (encList enc) (encList enc)) (encList enc) :=
  (ComputableTidilyInDegree.listAppend enc).computableTidilyInPolyTime

/-- Prepend computed data. The result encoding determines the element encoding before
`fun_prop` searches for the two component certificates. -/
@[fun_prop]
theorem cons' {head : γ → α} {tail : γ → List α}
    (hhead : ComputableTidilyInPolyTime head encIn encA)
    (htail : ComputableTidilyInPolyTime tail encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => head x :: tail x) encIn (encList encA) :=
  (cons encA).comp (hhead.prod htail)

/-- Concatenate computed lists, inferring their shared encoding from the result. -/
@[fun_prop]
theorem listAppend' {left right : γ → List α}
    (hleft : ComputableTidilyInPolyTime left encIn (encList encA))
    (hright : ComputableTidilyInPolyTime right encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => left x ++ right x) encIn (encList encA) :=
  (listAppend encA).comp (hleft.prod hright)

/-- Reverse a framed list; the accumulator is a permutation of a prefix of the input. -/
@[fun_prop]
theorem listReverse (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime List.reverse (encList enc) (encList enc) := by
  have h := foldl' (encA := enc) (encL := encList enc)
    (step := fun reversed value => value :: reversed) (init := fun _ => [])
    (id' (encIn := encList enc)) (const [])
    (show ComputableTidilyInPolyTime (fun p : List α × α => p.2 :: p.1)
      (encPair (encList enc) enc) (encList enc) by fun_prop)
    (B := fun list => (encList enc list).length) .self (fun list i _ => by
      simpa using length_encList_take_le enc list i)
  simpa using h

/-- Reverse a computed framed list, inferring its element encoding from the result. -/
@[fun_prop]
theorem listReverseWithInput {list : γ → List α}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun a => (list a).reverse) encIn (encList encA) :=
  (listReverse encA).comp hlist

/-- Keep the elements passing a polynomial-time test with a fixed parameter.
The input list may have any polynomial encoded length. -/
theorem filterWith {test : π × α → Bool} {par : γ → π} {list : γ → List α}
    (htest : ComputableTidilyInPolyTime test (encPair encP encA) encBool)
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (list x).filter fun a => test (par x, a))
      encIn (encList encA) := by
  obtain ⟨d, e, htest⟩ := htest.exists_degree
  exact (ComputableTidilyInDegree.filterWith htest
    (ComputableTidilyInDegree.fst encP (encList encA))
    (ComputableTidilyInDegree.snd encP (encList encA))).computableTidilyInPolyTime.comp
      (hpar.prod hlist)

/-- Filter with a predicate that captures the original input. -/
@[fun_prop]
theorem filterWithInput {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (htest : ComputableTidilyInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableTidilyInPolyTime (fun x => (list x).filter (test x)) encIn (encList encA) :=
  filterWith htest id' hlist

/-- Map a polynomial-time function with a fixed parameter over a polynomial-time computable list.
The list may have any polynomial encoded length. -/
theorem mapWith {f : π × α → β} {par : γ → π} {list : γ → List α}
    (hf : ComputableTidilyInPolyTime f (encPair encP encA) encB)
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (list x).map fun a => f (par x, a))
      encIn (encList encB) := by
  obtain ⟨d, e, hf⟩ := hf.exists_degree
  exact (ComputableTidilyInDegree.mapWith hf
    (ComputableTidilyInDegree.fst encP (encList encA))
    (ComputableTidilyInDegree.snd encP (encList encA))).computableTidilyInPolyTime.comp
      (hpar.prod hlist)

/-- Map a function that also uses the original input. A single joint certificate in the input
and list element makes the cost uniform across all elements. The list certificate is supplied
first so that `fun_prop` can infer its element encoding before checking the body. -/
@[fun_prop]
theorem mapWithInput {f : γ → α → β} {list : γ → List α}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2)
      (encPair encIn encA) encB) :
    ComputableTidilyInPolyTime (fun x => (list x).map (f x)) encIn (encList encB) :=
  mapWith hf id' hlist

/-- A polynomial-time function can be mapped over a list in polynomial time. -/
@[fun_prop]
theorem map {f : α → β} (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (List.map f) (encList encA) (encList encB) :=
  mapWith (hf.comp (snd encBool encA)) (const true) id'

private theorem foldl_append (l : List (List α)) (acc : List α) :
    l.foldl (· ++ ·) acc = acc ++ l.flatten := by
  simpa only [List.map_id_fun, id_eq] using
    (List.foldl_append_eq_append (l := l) (f := id) (l' := acc))

private theorem length_encList_flatten_le (enc : α ↪ List Bool) (l : List (List α)) :
    (encList enc l.flatten).length ≤ (encList (encList enc) l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, encList_append, List.length_append, encList_cons, length_frame]
    lia

/-- Concatenating a list of lists is polynomial-time. -/
@[fun_prop]
theorem flatten (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime List.flatten (encList (encList enc)) (encList enc) := by
  have h := foldl' (list := id) (step := fun acc a => acc ++ a) id' (const [])
    (ComputableTidilyInDegree.listAppend enc).computableTidilyInPolyTime
    (B := fun l => (encList (encList enc) l).length) .self (fun l i _ => by
      rw [foldl_append, List.nil_append]
      exact (length_encList_flatten_le enc (l.take i)).trans
        (length_encList_take_le (encList enc) l i))
  simpa only [foldl_append, List.nil_append, id_eq] using h

/-- Concatenate polynomial-time lists computed from each element and a fixed parameter. -/
theorem flatMapWith {f : π × α → List β} {par : γ → π} {list : γ → List α}
    (hf : ComputableTidilyInPolyTime f (encPair encP encA) (encList encB))
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (list x).flatMap fun a => f (par x, a))
      encIn (encList encB) := by
  simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    (flatten encB).comp (mapWith hf hpar hlist)

/-- Concatenate lists computed jointly from the original input and each list element.
Like `mapWithInput`, this is a composition rule for `fun_prop`. -/
@[fun_prop]
theorem flatMapWithInput {f : γ → α → List β} {list : γ → List α}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2)
      (encPair encIn encA) (encList encB)) :
    ComputableTidilyInPolyTime (fun x => (list x).flatMap (f x)) encIn (encList encB) :=
  flatMapWith hf id' hlist

/-- The length of a list, in unary, including raw bit strings. -/
theorem length (enc : α ↪ List Bool) {encL : List α ↪ List Bool} [ListEncoding enc encL]
    [SizedListEncoding enc encL] :
    ComputableTidilyInPolyTime (fun l : List α => l.length) encL encUnary := by
  have h := foldl' (encA := enc) (encL := encL) (list := id)
    (step := fun n _ => n + 1) id' (const 0)
    (ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp (fst encUnary enc))
    (B := fun l => (encL l).length) .self (fun l i _ => by
      simpa [List.foldl_const] using (Nat.min_le_right i l.length).trans
        (SizedListEncoding.length_le (encA := enc) (encL := encL) l))
  simpa [List.foldl_const] using h

/-- Length of a framed list; the element encoding is inferred from the list encoding. -/
@[fun_prop]
theorem length_list (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime (fun l : List α => l.length) (encList enc) encUnary := length enc

/-- Enumerate `0, …, n - 1`, with the bound and the elements in unary. -/
@[fun_prop]
theorem range : ComputableTidilyInPolyTime List.range encUnary (encList encUnary) :=
  ComputableInPolyTime.range.tidy

/-- Repeat a computed value a computed unary number of times, charging every copy and delimiter. -/
@[fun_prop]
theorem replicate {count : γ → ℕ} {value : γ → α}
    (hcount : ComputableTidilyInPolyTime count encIn encUnary)
    (hvalue : ComputableTidilyInPolyTime value encIn encA) :
    ComputableTidilyInPolyTime (fun x => List.replicate (count x) (value x))
      encIn (encList encA) := by
  simpa only [Function.comp_def, List.map_const', List.length_range] using
    mapWithInput (f := fun x _ => value x) (range.comp hcount)
      (hvalue.comp (fst encIn encUnary))

/-- Scan any readable, size-bounded list encoding for a predicate match. -/
theorem anyWithEncoding {encL : List α ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] {test : π × α → Bool} {par : γ → π} {list : γ → List α}
    (htest : ComputableTidilyInPolyTime test (encPair encP encA) encBool)
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn encL) :
    ComputableTidilyInPolyTime (fun x => (list x).any fun a => test (par x, a)) encIn encBool := by
  have heq (p : π) (l : List α) (b : Bool) :
      l.foldl (fun b a => b || test (p, a)) b = (b || l.any fun a => test (p, a)) := by
    induction l generalizing b <;> simp [*, Bool.or_assoc]
  have hstep : ComputableTidilyInPolyTime
      (fun q : (π × Bool) × α => q.1.2 || test (q.1.1, q.2))
      (encPair (encPair encP encBool) encA) encBool := by fun_prop
  have h := foldlWith (encA := encA) (encB := encBool)
    (step := fun p b a => b || test (p, a))
    hpar hlist (const false) hstep (B := fun _ => 1) (.const 1)
    (fun _ _ _ => by simp)
  simpa only [heq, Bool.false_or] using h

/-- Test whether any element satisfies a polynomial-time predicate with a fixed parameter. -/
theorem anyWith {test : π × α → Bool} {par : γ → π} {list : γ → List α}
    (htest : ComputableTidilyInPolyTime test (encPair encP encA) encBool)
    (hpar : ComputableTidilyInPolyTime par encIn encP)
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (list x).any fun a => test (par x, a)) encIn encBool :=
  anyWithEncoding htest hpar hlist

/-- Test whether any list element satisfies a predicate that captures the original input. -/
@[fun_prop]
theorem anyWithInput {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (htest : ComputableTidilyInPolyTime (fun p : γ × α => test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableTidilyInPolyTime (fun x => (list x).any (test x)) encIn encBool :=
  anyWith htest id' hlist

/-- Drop a unary number of elements from a sized list encoding, including raw bit strings. -/
theorem dropUnary {encL : List α ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] :
    ComputableTidilyInPolyTime (fun p : List α × ℕ => p.1.drop p.2)
      (encPair encL encUnary) encL :=
  (ComputableInPolyTime.dropUnary (encA := encA) (encL := encL)).tidy

/-- Drop a computed unary number of elements from a computed framed list. -/
@[fun_prop]
theorem listDropWithInput {list : γ → List α} {count : γ → ℕ}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hcount : ComputableTidilyInPolyTime count encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (list x).drop (count x)) encIn (encList encA) :=
  (dropUnary (encA := encA)).comp (hlist.prod hcount)

/-- Take a unary number of framed-list elements using certified reversal and dropping. -/
@[fun_prop]
theorem takeUnary (enc : α ↪ List Bool) : ComputableTidilyInPolyTime
    (fun p : List α × ℕ => p.1.take p.2) (encPair (encList enc) encUnary) (encList enc) := by
  have h : ComputableTidilyInPolyTime
      (fun p : List α × ℕ => (p.1.reverse.drop (p.1.length - p.2)).reverse)
      (encPair (encList enc) encUnary) (encList enc) := by fun_prop
  simpa only [← List.reverse_take, List.reverse_reverse] using h

/-- Take a computed unary number of elements from a computed framed list. -/
@[fun_prop]
theorem listTakeWithInput {list : γ → List α} {count : γ → ℕ}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hcount : ComputableTidilyInPolyTime count encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (list x).take (count x)) encIn (encList encA) :=
  (takeUnary encA).comp (hlist.prod hcount)

/-- List lookup with a fixed default and a unary index, including lookup in raw bit strings. -/
@[fun_prop]
theorem listGetD {encL : List α ↪ List Bool} [ListEncoding encA encL]
    [SizedListEncoding encA encL] (d : α) :
    ComputableTidilyInPolyTime (fun p : List α × ℕ => p.1.getD p.2 d)
      (encPair encL encUnary) encA :=
  (ComputableInPolyTime.listGetD (encA := encA) (encL := encL) d).tidy

end Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-! ### Plain polynomial-time automation -/

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Read the head of any list encoding with a fixed fallback. -/
@[fun_prop]
theorem headD {α : Type}
    {encA : α ↪ List Bool}
    {encL : List α ↪ List Bool}
    [_inst3 : ListEncoding encA encL]
    (fallback : α) :
    ComputableInPolyTime (fun (list : List α) => list.headD fallback)
  encL encA :=
  .of_tidy (@Turing.MultiTapeTM.ComputableTidilyInPolyTime.headD α encA encL _inst3 fallback)

/-- Length of a raw bit string. -/
@[fun_prop]
theorem length_bits :
    ComputableInPolyTime (fun (l : List Bool) => l.length)
  encBits encUnary :=
  Internal.DecoderWords.unary_degree.computableInPolyTime

/-- Length of a computed raw word, fixing the intermediate encoding for proof search. -/
@[fun_prop]
theorem length_bits_comp {α : Type} {input : α ↪ List Bool} {word : α → List Bool}
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => (word a).length) input encUnary :=
  length_bits.comp hword

end Turing.MultiTapeTM.ComputableInPolyTime
