import GeneralDeltaIP.Assignment.Dual
import Mathlib.Combinatorics.Hall.Basic

/-! # A permutation of tight edges

Raise the price at each selected row by one, and lower it at each
tight neighbor by one. Every other allowed edge has integral slack
at least one. At a maximum this gives Hall's inequality.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Assignment

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {c : U → U → ℤ} {r s : U → ℤ}

private theorem indicator {S : Finset U} (sub : S ⊆ A) :
    (∑ x ∈ A, if x ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [sum_ite_mem, inter_eq_right.mpr sub]
  simp

theorem tight (good : Feasible E A c r s)
    (best : ∀ r' s', Feasible E A c r' s' → price A r' s' ≤ price A r s) :
    Covers (fun x y ↦ E x y ∧ r x + s y = c x y) A := by
  let F := fun x : A ↦ A.filter (fun y ↦ E x y ∧ r x + s y = c x y)
  have hall (S : Finset A) : S.card ≤ (S.biUnion F).card := by
    let T := S.image (fun x : A ↦ x.val)
    let N := S.biUnion F
    have rows : T ⊆ A := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact i.property
    have cols : N ⊆ A := by
      intro y hy
      obtain ⟨i, _, h⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp h).1
    let r' := fun x ↦ r x + if x ∈ T then 1 else 0
    let s' := fun y ↦ s y - if y ∈ N then 1 else 0
    have feasible : Feasible E A c r' s' := by
      intro x hx y hy edge
      have le := good x hx y hy edge
      have tight_mem (h : x ∈ T) (eq : r x + s y = c x y) : y ∈ N := by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hy, edge, eq⟩⟩
      dsimp only [r', s']
      split_ifs with h k k
      · omega
      · have ne := mt (tight_mem h) k
        omega
      · omega
      · omega
    have bound := best _ _ feasible
    dsimp only [price, r', s'] at bound
    have size : T.card = S.card := card_image_of_injective _ Subtype.val_injective
    rw [sum_add_distrib, sum_sub_distrib, indicator rows, indicator cols, size] at bound
    change S.card ≤ N.card
    omega
  obtain ⟨f, inj, hit⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  let σ := fun x ↦ if h : x ∈ A then f ⟨x, h⟩ else x
  have val (x) (h : x ∈ A) : σ x = f ⟨x, h⟩ := dite_eq_left h
  have valid (x) (hx : x ∈ A) : σ x ∈ A ∧ E x (σ x) ∧ r x + s (σ x) = c x (σ x) := by
    rw [val _ hx]
    exact mem_filter.mp (hit ⟨x, hx⟩)
  have unique : Set.InjOn σ A := by
    intro x hx y hy eq
    rw [val _ hx, val _ hy] at eq
    exact congrArg Subtype.val (inj eq)
  have eq : A.image σ = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx ↦ (valid x hx).1) (card_image_iff.mpr unique).ge
  refine ⟨σ, ⟨fun x hx ↦ (valid x hx).1, unique, ?_⟩, fun x hx ↦ (valid x hx).2⟩
  intro y hy
  have m : y ∈ A.image σ := eq.symm ▸ (show y ∈ A from hy)
  exact mem_image.mp m

end GroupOptimization.GeneralDeltaIP.Flow.Assignment
