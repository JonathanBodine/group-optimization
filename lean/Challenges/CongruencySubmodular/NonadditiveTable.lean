module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Proposition C.5. Table labels that are not additive
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular
namespace Tables

/-- Proposition C.5. Γ x is the label set for pattern x. Each bit records whether
the corresponding singleton chain is selected. -/
def Γ : Bool × Bool → Finset (ZMod 3)
  | (false, false) => {0, 1}
  | (false, true) => {0}
  | (true, false) => {0, 2}
  | (true, true) => {0, 1}

end Tables

open GroupOptimization.Positive Tables

/-- Proposition C.5 (Table labels that are not additive). The four label sets satisfy
(6.1) for F = 0 and zero penalties. No additive labels with offset give exactly those
sets of values over the four membership patterns in any finite ring family. -/
theorem nonadditiveTable :
    -- For patterns x and y, ⊓ and ⊔ take the coordinatewise minimum and maximum.
    -- With F = 0 and zero penalties the inequality in (6.1) reads 0 ≤ 0, leaving the label sums.
    (∀ x y : Bool × Bool, ∀ a ∈ Γ x, ∀ b ∈ Γ y,
      ∃ c ∈ Γ (x ⊓ y), ∃ d ∈ Γ (x ⊔ y), c + d = a + b) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), RingFamily L →
      ∀ u v : V, u ≠ v → ¬ ∃ (offset : ZMod 3) (labels : V → ZMod 3),
        ∀ x : Bool × Bool,
          let members := L.filter fun X ↦ (decide (u ∈ X), decide (v ∈ X)) = x
          members.image (fun X ↦ offset + ∑ w ∈ X, labels w) = Γ x := by
  sorry

end GroupOptimization.CongruencySubmodular
