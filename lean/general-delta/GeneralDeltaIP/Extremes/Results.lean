import GeneralDeltaChallenges.HeightPacking
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-! # Covering a finite preorder from above and below

A smallest coinitial set is an antichain of minimal elements. This
selects one representative of each minimal equivalence class, even
when the order is not antisymmetric. Duality gives the upper cover.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

private theorem lower_cover {V : Type} [Preorder V] [Fintype V] {k : ℕ}
    (lo : ∀ A : Finset V, (∀ x ∈ A, ∀ y, y ≤ x → x ≤ y) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k) :
    ∃ A : Finset V, A.card ≤ k ∧ ∀ x, ∃ a ∈ A, a ≤ x := by
  classical
  let choices := (univ : Finset V).powerset.filter fun A ↦ ∀ x, ∃ a ∈ A, a ≤ x
  obtain ⟨A, hA, best⟩ := choices.exists_min_image card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, fun x ↦ ⟨x, mem_univ x, le_rfl⟩⟩⟩
  have cover := (mem_filter.mp hA).2
  have anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y := by
    intro x hx y hy le
    by_contra ne
    apply (card_erase_lt_of_mem hy).not_ge
    apply best
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), fun z ↦ ?_⟩
    obtain ⟨a, ha, haz⟩ := cover z
    by_cases eq : a = y
    · subst a
      exact ⟨x, mem_erase.mpr ⟨ne, hx⟩, le.trans haz⟩
    exact ⟨a, mem_erase.mpr ⟨eq, ha⟩, haz⟩
  refine ⟨A, lo A ?_ anti, cover⟩
  intro x hx y hy
  obtain ⟨a, ha, le⟩ := cover y
  rwa [← anti a ha x hx (le.trans hy)]

/-- Bounds on antichains of minimal and maximal elements suffice for
bounded lower and upper covers. -/
theorem extremes_of_antichains {V : Type} [Preorder V] [Fintype V] {k : ℕ}
    (lo : ∀ A : Finset V, (∀ x ∈ A, ∀ y, y ≤ x → x ≤ y) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k)
    (hi : ∀ A : Finset V, (∀ x ∈ A, ∀ y, x ≤ y → y ≤ x) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k) : Extremes V k := by
  obtain ⟨A, ha, lower⟩ := lower_cover lo
  obtain ⟨B, hb, upper⟩ := lower_cover (V := Vᵒᵈ) (k := k) fun B maximal anti ↦
    hi B maximal fun x hx y hy le ↦ (anti y hy x hx le).symm
  exact ⟨A, B, ha, hb, fun x ↦ ⟨lower x, upper x⟩⟩

end GroupOptimization.GeneralDeltaIP.Packing
