import GeneralDeltaIP.CrossingBound.Pair
import GeneralDeltaIP.ProductPacking.Results

/-!
# Bounding a family crossing the same gate

The product packing estimate bounds either the given fractional family
or the integral supply of opposite traces. In the latter case the supply
estimate gives the claimed bound on the fractional family.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain

theorem crossingBound_of_opposite : OppositeSupply → CrossingBound := by
  intro supply N n e d C k b D R B hd center sealedR cap g t root left right I _ f w
    through hw load
  choose u work _ mark proj trace using through
  have load' (a) : ∑ i, w i * (u i (D.π a) : ℝ) ≤ 1 := by
    simpa only [← proj, Function.comp_apply] using load a
  obtain ⟨m, v, good, disj, bound⟩ :=
    supply D R B hd center sealedR cap g.σ t g.balance root u w work trace hw load'
  have pairs (i j) : ∃ x, (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧
      ∀ a, 0 ≤ x a ∧ x a ≤ f i a + v j (D.π a) := by
    rw [← proj i]
    exact Crossing.pair g (work i) (good j).1 (mark i) (good j).2.2.2
      (trace i) (good j).2.2.1
  have pos (i a) : 0 ≤ f i a := by
    rw [← proj i]
    exact (work i).pos a
  rcases productPacking _ _ f (fun j ↦ v j ∘ D.π) w left right hw pos
      (fun j ↦ (good j).1.pos) load disj pairs with small | few
  · have le : 4 * b ≤ d * ((B.card + 2) * (C + 1) + k + 4*b) := by
      exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hd)
    exact small.trans (by exact_mod_cast le)
  · apply bound.trans
    push_cast
    gcongr
    exact_mod_cast few

end GroupOptimization.GeneralDeltaIP.Packing
