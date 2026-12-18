/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.DropRight

/-!
# List append boundaries and unary delimiters

## Main results

* `List.rdropWhile_append`: drop matching suffix elements across an append boundary.
* `List.zip_tail_append_cons`: split adjacent pairs at a shared boundary element.
* `List.append_cons_inj_of_notMem_prefix`: two splits of a list at an element that occurs in
  neither prefix coincide.
* `List.exists_eq_append_cons_of_exists_mem`: a list with an element satisfying `p` splits at its
  first such element.
* `List.flatMap_singleton_injective`: a substitution by singletons is injective on words whenever
  the underlying map is injective.
* `List.replicate_not_append_cons_inj`, `List.replicate_true_append_false_inj`: a unary block
  followed by its delimiter determines both its length and the remaining suffix.
* `List.idxOf_replicate_append_cons_of_ne`, `List.idxOf_false_replicate_append`,
  `List.idxOf_true_replicate_false_append`: the index of a delimiter following a unary block.
* `List.eq_replicate_idxOf_false`, `List.eq_replicate_idxOf_true`: canonical decomposition of a
  word by its first delimiter.
-/

@[expose] public section

/-- Dropping from the right of an appended list drops from the suffix first. -/
theorem List.rdropWhile_append {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).rdropWhile p =
      if l₂.rdropWhile p = [] then l₁.rdropWhile p else l₁ ++ l₂.rdropWhile p := by
  simp only [List.rdropWhile, List.reverse_append, List.dropWhile_append]
  by_cases h : l₂.reverse.dropWhile p = []
  · simp [h]
  · simp [h]
