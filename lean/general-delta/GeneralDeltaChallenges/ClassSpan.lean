import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Union

/-! # Sums on classes of identical membership in low-cost lattice members -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

/-- The annihilator formulation of the class span bound. The weights may take
values in any additive commutative group, in particular in any prime field. -/
def ClassSpan : Prop :=
  ∀ {V K : Type} [DecidableEq V] [AddCommGroup K]
    (D : Finset V) (L : Finset (Finset V)) (c : Finset V → ℚ) (t : ℚ),
    ∅ ∈ L → D ∈ L → (∀ S ∈ L, S ⊆ D) →
    (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L) →
    (∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) →
    (∀ S ∈ L, 0 ≤ c S) →
    (∀ A ∈ L, ∀ B ∈ L, c (A ∪ B) + c (A ∩ B) ≤ c A + c B) →
    c ∅ ≤ t → c D ≤ t →
    ∀ f : V → K, (∀ S ∈ L, c S ≤ 2 * t → ∑ x ∈ S, f x = 0) →
    ∀ v ∈ D, ∑ x ∈ D.filter (fun x ↦ ∀ S ∈ L, c S ≤ t → (x ∈ S ↔ v ∈ S)), f x = 0

end GroupOptimization.GeneralDeltaIP.PolyHit
