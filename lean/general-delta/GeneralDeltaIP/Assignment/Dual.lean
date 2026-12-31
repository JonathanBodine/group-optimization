import GeneralDeltaChallenges.PortMatching
import Mathlib.Data.Finset.Max

/-! # Integral prices for the assignment problem

A permutation cover bounds the sum of all row and column prices.
Integrality then gives a maximizing feasible pair.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Assignment

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {σ : U → U}

def Feasible (E : U → U → Prop) (A : Finset U) (c : U → U → ℤ) (r s : U → ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, E x y → r x + s y ≤ c x y

def price (A : Finset U) (r s : U → ℤ) : ℤ := (∑ x ∈ A, r x) + ∑ y ∈ A, s y

theorem perm_sum (bij : Set.BijOn σ A A) (r : U → ℤ) :
    ∑ x ∈ A, r (σ x) = ∑ x ∈ A, r x :=
  sum_nbij σ (fun _ m ↦ bij.mapsTo m) bij.injOn bij.surjOn (fun _ _ ↦ rfl)

theorem maximum (cover : Covers E A) (c : U → U → ℤ) :
    ∃ r s, Feasible E A c r s ∧
      ∀ r' s', Feasible E A c r' s' → price A r' s' ≤ price A r s := by
  obtain ⟨σ, bij, edge⟩ := cover
  let P := fun z ↦ ∃ r s, Feasible E A c r s ∧ price A r s = z
  have upper : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨∑ x ∈ A, c x (σ x), ?_⟩
    rintro _ ⟨r, s, good, rfl⟩
    rw [price, ← perm_sum bij s, ← sum_add_distrib]
    exact sum_le_sum fun x hx ↦ good x hx _ (bij.mapsTo hx) (edge x hx)
  have some : ∃ z, P z := by
    let costs := (A ×ˢ A).image (fun q ↦ c q.1 q.2)
    obtain ⟨m, _, low⟩ := (insert 0 costs).exists_min_image id (insert_nonempty ..)
    refine ⟨_, (fun _ ↦ m), (fun _ ↦ 0), ?_, rfl⟩
    intro x hx y hy _
    rw [add_zero]
    exact low _ (mem_insert_of_mem (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩))
  obtain ⟨_, ⟨r, s, good, rfl⟩, best⟩ := Int.exists_greatest_of_bdd upper some
  exact ⟨r, s, good, fun r' s' h ↦ best _ ⟨r', s', h, rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Flow.Assignment
