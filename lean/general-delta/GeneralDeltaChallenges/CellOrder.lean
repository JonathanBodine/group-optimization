import GeneralDeltaChallenges.Clique

/-! # From marked cells to bounded blocks

A cell has at most three public vertices, with one parity constraint.
This controls its cut order. If the original space has controlled shores,
enough marks outside each cell then force the cell itself to be small.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary

/-- A comparison in the dual polarity by a kernel on a direct sum of
blocks of size at most `d`. The marking is no longer needed. -/
def BoundedModel {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (b d : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
      (A W : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
      ∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ d

def CellOrder : Prop :=
  (∀ {ι V C : Type} [Fintype ι] [Fintype V] (A : Submodule (ZMod 2) (ι → ZMod 2))
    (tag : ι → C) (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    Cells A tag f → ∀ c, cutOrder (A ⊓ LinearMap.ker f) (tag ⁻¹' {c}) ≤ 2) ∧
  (∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (b l n : ℕ) (g : ℕ → ℕ), Model U b l n → Minimum.Controlled U g →
    Monotone g → l + g (2 + 2 * b) < n → BoundedModel U b (g (2 + 2 * b)))

end GroupOptimization.GeneralDeltaIP.Pair
