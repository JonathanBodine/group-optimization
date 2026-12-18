/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: derive encoded prefix/filter bounds from Mathlib's `List.Sublist.flatMap`.
-- vendored: the append identity lives in `Encodings.List` for plain encoding clients.

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.EncLen

/-!
# List operations with bounds of given degrees

Operations on lists encoded by `Turing.MultiTapeTM.encList`, with explicit degrees
(`Turing.MultiTapeTM.ComputableTidilyInDegree`): adding an element at either end and concatenation
in linear time; finding the first element that passes a test and keeping the elements that pass a
test, one degree above the test. The tests may depend on a parameter.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInDegree.cons`, `.snoc`, `.listAppend`.
* `Turing.MultiTapeTM.ComputableTidilyInDegree.findWith`: the first element passing a test.
* `Turing.MultiTapeTM.ComputableTidilyInDegree.filterWith`: the elements passing a test.
-/

namespace Turing.MultiTapeTM

variable {α : Type}

/-- A prefix is no longer than the list. -/
public lemma length_encList_take_le (enc : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encList enc (l.take i)).length ≤ (encList enc l).length :=
  ((List.take_sublist i l).flatMap (frame ∘ enc)).length_le

/-- An element is no longer than the encoded list. -/
public lemma length_le_encList_of_mem (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  induction l <;> grind [encList_cons, length_frame]

-- vendored: universe-polymorphic `α`, as this library's users need (crei's file has `α : Type`).
/-- The number of elements is at most the length of the encoded list. -/
public lemma length_le_length_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l <;> grind [encList_cons, length_frame]

namespace ComputableTidilyInDegree

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Adding an element in front: the identity on encoded words. -/
public theorem cons (enc : α ↪ List Bool) :
    ComputableTidilyInDegree (fun p : α × List α => p.1 :: p.2) (encPair enc (encList enc))
      (encList enc) 1 1 :=
  of_eq fun _ => rfl

/-- Adding an element at the end. -/
public theorem snoc (enc : α ↪ List Bool) :
    ComputableTidilyInDegree (fun p : List α × α => p.1 ++ [p.2]) (encPair (encList enc) enc)
      (encList enc) 1 1 :=
  ((fst (encList enc) enc).append ((of_linear
    (ComputableInDegree.of_frame (f := id) (encIn := enc)
      (encMid := encFramed enc) fun _ => rfl)).comp (snd (encList enc) enc))
    (enc₂ := encFramed enc) fun _ => by simp).mono

/-- Concatenation. -/
public theorem listAppend (enc : α ↪ List Bool) :
    ComputableTidilyInDegree (fun p : List α × List α => p.1 ++ p.2)
      (encPair (encList enc) (encList enc)) (encList enc) 1 1 :=
  ((fst (encList enc) (encList enc)).append (snd (encList enc) (encList enc))
    fun _ => by simp).mono

/-! ### Finding and filtering -/

variable {π : Type} {encP : π ↪ List Bool} {enc : α ↪ List Bool} {dt et dP eP dL : ℕ}

/-- One step of keeping the elements that pass the test `t`. -/
@[expose] public def filterStep (t : π × α → Bool) (p : π) (acc : List α) (a : α) : List α :=
  if t (p, a) then acc ++ [a] else acc

public lemma foldl_filterStep (t : π × α → Bool) (p : π) (l acc : List α) :
    l.foldl (filterStep t p) acc = acc ++ l.filter fun a => t (p, a) := by
  induction l generalizing acc <;> grind [filterStep]

public lemma length_encList_filter_le (enc : α ↪ List Bool) (f : α → Bool) (l : List α) :
    (encList enc (l.filter f)).length ≤ (encList enc l).length :=
  (List.filter_sublist.flatMap (frame ∘ enc)).length_le

/-- The elements of `list x` passing the test `t` with the parameter `par x`, for a list of linear
size. -/
public theorem filterWith {t : π × α → Bool} {par : γ → π} {list : γ → List α}
    (ht : ComputableTidilyInDegree t (encPair encP enc) encBool dt et)
    (hpar : ComputableTidilyInDegree par encIn encP dP eP)
    (hlist : ComputableTidilyInDegree list encIn (encList enc) dL 1) :
    ComputableTidilyInDegree (fun x => (list x).filter fun a => t (par x, a)) encIn
      (encList enc) (max (max dL dP) (1 + max 1 dt * max 1 eP)) 1 := by
  have hq := fst (encPair encP (encList enc)) enc
  have hel := snd (encPair encP (encList enc)) enc
  have h := (ht.comp (hq.fst'.prod hel)).ite (((snoc enc).comp (hq.snd'.prod hel)).restrict _)
    (hq.snd'.restrict _)
  simp only [max_self, Nat.one_mul, Nat.mul_one] at h
  have hstep : ComputableTidilyInDegree
      (fun q : (π × List α) × α => filterStep t q.1.1 q.1.2 q.2)
      (encPair (encPair encP (encList enc)) enc) (encList enc) (max 1 dt) 1 := by
    convert h.mono (d' := max 1 dt) (e' := 1) using 1
    funext ⟨⟨p, acc⟩, a⟩
    simp [filterStep]
  have hfold := foldlWith (encL := encList enc) (encB := encList enc) hpar hlist
    (const []) hstep (B := fun x => (encList enc (list x)).length) hlist.2
    (fun x i hi => by
      rw [foldl_filterStep, List.nil_append]
      exact (length_encList_filter_le enc _ _).trans (length_encList_take_le enc _ _))
  convert hfold.mono (d' := max (max dL dP) (1 + max 1 dt * max 1 eP)) (e' := 1)
    (max_le (by have := le_max_right (max dL dP) (1 + max 1 dt * max 1 eP); omega)
      (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1))) using 1
  funext x
  rw [foldl_filterStep, List.nil_append]

/-- One step of mapping with the parameter `p`. -/
@[expose] public def mapStep {β : Type} (f : π × α → β) (p : π) (acc : List β) (a : α) :
    List β :=
  acc ++ [f (p, a)]

public lemma foldl_mapStep {β : Type} (f : π × α → β) (p : π) (l : List α) (acc : List β) :
    l.foldl (mapStep f p) acc = acc ++ l.map fun a => f (p, a) := by
  induction l generalizing acc <;> simp [mapStep, *]

/-- Mapping `f` with the parameter `par x` over `list x`, for a parameter and a list of linear
size. -/
public theorem mapWith {β : Type} {encB : β ↪ List Bool} {f : π × α → β} {par : γ → π}
    {list : γ → List α} {df ef : ℕ} (hf : ComputableTidilyInDegree f (encPair encP enc) encB df ef)
    (hpar : ComputableTidilyInDegree par encIn encP dP 1)
    (hlist : ComputableTidilyInDegree list encIn (encList enc) dL 1) :
    ComputableTidilyInDegree (fun x => (list x).map fun a => f (par x, a)) encIn
      (encList encB) (max (max dL dP) (1 + max 1 (max df ef) * (ef + 1))) (ef + 1) := by
  obtain ⟨c, hcd⟩ := hf.2
  -- a bound on the encoded images of the elements
  set S : γ → ℕ := fun x => 2 * (encP (par x)).length + 1 + (encList enc (list x)).length
  have hS : DegreeBounded (fun x => (encIn x).length) S 1 :=
    ((hpar.2.smul 2).add_const 1).add hlist.2
  have himg (x : γ) (a : α) (ha : a ∈ list x) : (encB (f (par x, a))).length ≤ c * (S x + 1) ^ ef :=
    (hcd _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by
      have := length_le_encList_of_mem enc ha
      simp only [length_encPair, S]
      omega) ef))
  have hq := fst (encPair encP (encList encB)) enc
  have hel := snd (encPair encP (encList encB)) enc
  have hfold := foldlWith (encL := encList enc) (encB := encList encB) hpar hlist
    (const []) (step := mapStep f) ((snoc encB).comp (hq.snd'.prod (hf.comp (hq.fst'.prod hel))))
    (B := fun x => (encList enc (list x)).length * (2 * (c * (S x + 1) ^ ef) + 1))
    (hlist.2.mul (((DegreeBounded.comp (size' := id) (v := fun n => c * (n + 1) ^ ef)
      ⟨c, fun _ => le_rfl⟩ hS).smul 2).add_const 1))
    (fun x i hi => by
      rw [foldl_mapStep, List.nil_append]
      refine (length_encList_le encB _ (b := c * (S x + 1) ^ ef) fun b hb => ?_).trans ?_
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact himg x a (List.mem_of_mem_take ha)
      · refine Nat.mul_le_mul_right _ ?_
        have := length_le_length_encList enc (list x)
        simp only [List.length_map, List.length_take]
        omega)
  simp only [max_self, Nat.one_mul, Nat.mul_one] at hfold
  convert hfold.mono (d' := max (max dL dP) (1 + max 1 (max df ef) * (ef + 1))) (e' := ef + 1)
    (max_le (by have := le_max_right (max dL dP) (1 + max 1 (max df ef) * (ef + 1)); omega)
      (le_max_of_le_right (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1)))
    (by omega) using 1
  funext x
  rw [foldl_mapStep, List.nil_append]

/-! ### Arithmetic on unary numbers and integers -/

/-- Truncated subtraction of unary numbers. -/
public theorem unary_sub :
    ComputableTidilyInDegree (fun p : ℕ × ℕ => p.1 - p.2) (encPair encUnary encUnary)
      encUnary 2 1 := by
  have hrep (a b : ℕ) : (List.replicate b true).foldl (fun n _ => n - 1) a = a - b := by
    induction b generalizing a with
    | zero => rfl
    | succ b ih => rw [List.replicate_succ, List.foldl_cons, ih]; omega
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encUnary)
    (list := fun p : ℕ × ℕ => List.replicate p.2 true) (step := fun n _ => n - 1)
    ((of_eq (f := fun n => List.replicate n true) (encIn := encUnary) (encMid := encBits)
      fun _ => rfl).comp (snd encUnary encUnary))
    (fst encUnary encUnary) (unary_pred.comp (fst encUnary encBool))
    (B := fun p => (encPair encUnary encUnary p).length) .self (fun p i hi => by
      rw [List.take_replicate, hrep]
      simp only [encPair_apply, encUnary_apply, List.length_append, length_frame,
        List.length_replicate]
      omega)
  convert hfold.mono (d' := 2) (e' := 1) using 1
  funext p
  rw [hrep]

/-- The minimum of unary numbers. -/
public theorem unary_min :
    ComputableTidilyInDegree (fun p : ℕ × ℕ => min p.1 p.2) (encPair encUnary encUnary)
      encUnary 2 1 := by
  convert (unary_sub.comp ((fst encUnary encUnary).prod unary_sub)).mono (d' := 2) (e' := 1)
    using 1
  funext p
  simp only [Function.comp_apply]
  omega

end ComputableTidilyInDegree

end Turing.MultiTapeTM
