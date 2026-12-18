import GroupOptimization.Local.Flow

/-!
# Membership formulation of Proposition C.5
-/

noncomputable section

namespace GroupOptimization

namespace CongruencySubmodular

open GroupOptimization.Positive Positive.Local.Flow

/-- Membership formulation of Proposition C.5. -/
theorem nonadditiveTableMembership :
    (∀ x y z t : Bool, ∀ a ∈ labels x y, ∀ b ∈ labels z t,
      ∃ c ∈ labels (x && z) (y && t), ∃ d ∈ labels (x || z) (y || t), c + d = a + b) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), UnionInterClosed L →
      ∀ x y : V, x ≠ y → ¬ ∃ (offset : ZMod 3) (weight : V → ZMod 3),
        ∀ i j g, g ∈ labels i j ↔ ∃ X ∈ L, decide (x ∈ X) = i ∧ decide (y ∈ X) = j ∧
          offset + ∑ v ∈ X, weight v = g := by
  refine ⟨uncross, ?_⟩
  rintro V _ _ L hL x y _ ⟨a, w, h⟩
  exact no_additive hL x y a w h

end CongruencySubmodular

end GroupOptimization
