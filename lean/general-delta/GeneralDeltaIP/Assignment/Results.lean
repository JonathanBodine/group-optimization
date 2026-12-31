import GeneralDeltaIP.Assignment.Tight

/-! # Symmetric assignment duality

The reverse permutation has the same cost. Its inequalities are
also tight since the total slack is zero. Adding both prices at
each vertex therefore yields an integer price for the doubled costs.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Assignment
open scoped Classical

theorem assignment {U : Type} (E : U → U → Prop) (A : Finset U)
    (sym : ∀ ⦃x y⦄, E x y → E y x) (c : U → U → ℤ) (sc : ∀ x y, c x y = c y x)
    (cover : Covers E A) :
    ∃ (σ : U → U) (u : U → ℤ), Set.BijOn σ A A ∧ (∀ x ∈ A, E x (σ x)) ∧
      (∀ x ∈ A, ∀ y ∈ A, E x y → u x + u y ≤ 2 * c x y) ∧
      (∀ x ∈ A, u x + u (σ x) = 2 * c x (σ x)) := by
  obtain ⟨r, s, good, best⟩ := Assignment.maximum cover c
  obtain ⟨σ, bij, hit⟩ := tight good best
  have rev (x) (hx : x ∈ A) : r (σ x) + s x ≤ c x (σ x) := by
    rw [sc]
    exact good _ (bij.mapsTo hx) x hx (sym (hit x hx).1)
  have reverse := (sum_eq_sum_iff_of_le rev).mp (by
    calc
      _ = ∑ x ∈ A, (r x + s (σ x)) := by
        rw [sum_add_distrib, perm_sum bij r, sum_add_distrib, perm_sum bij s]
      _ = _ := sum_congr rfl fun x hx ↦ (hit x hx).2)
  refine ⟨σ, fun x ↦ r x + s x, bij, fun x hx ↦ (hit x hx).1, ?_, ?_⟩
  · intro x hx y hy edge
    have fwd := good x hx y hy edge
    have back := (good y hy x hx (sym edge)).trans_eq (sc y x)
    dsimp only
    omega
  intro x hx
  have fwd := (hit x hx).2
  have back := reverse x hx
  dsimp only
  omega

end GroupOptimization.GeneralDeltaIP.Flow
