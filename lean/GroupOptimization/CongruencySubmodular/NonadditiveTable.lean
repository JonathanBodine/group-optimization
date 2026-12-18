import GroupOptimization.FirstBridges.TableMembership
import GroupOptimization.CongruencySubmodular.Families
import Mathlib.Order.Lattice

/-!
# Proposition C.5. Table labels that are not additive
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular
namespace Tables

attribute [-instance] ZMod.instField in
/-- Proposition C.5. Γ x is the label set for pattern x. Each bit records whether
the corresponding singleton chain is selected. -/
def Γ : Bool × Bool → Finset (ZMod 3)
  | (false, false) => {0, 1}
  | (false, true) => {0}
  | (true, false) => {0, 2}
  | (true, true) => {0, 1}

end Tables

open GroupOptimization.Positive Tables

attribute [-instance] ZMod.instField in
/-- Proposition C.5 (Table labels that are not additive). The four label sets satisfy
(6.1) for zero reward and penalties. No additive labels with offset give exactly those
sets of values over the four membership patterns in any finite ring family. -/
theorem nonadditiveTable :
    -- For patterns x and y, ⊓ and ⊔ take the coordinatewise minimum and maximum.
    -- Zero penalties and zero slack leave only the equality of label sums in (6.1).
    (∀ x y : Bool × Bool, ∀ a ∈ Γ x, ∀ b ∈ Γ y,
      ∃ c ∈ Γ (x ⊓ y), ∃ d ∈ Γ (x ⊔ y), c + d = a + b) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), RingFamily L →
      ∀ u v : V, u ≠ v → ¬ ∃ (offset : ZMod 3) (labels : V → ZMod 3),
        ∀ x : Bool × Bool,
          let members := L.filter fun X ↦ (decide (u ∈ X), decide (v ∈ X)) = x
          members.image (fun X ↦ offset + ∑ w ∈ X, labels w) = Γ x := by
  constructor
  · decide
  rintro V _ _ L hL u v hne ⟨a, w, h⟩
  apply nonadditiveTableMembership.2 V L hL.closed u v hne
  refine ⟨a, w, fun i j g ↦ ?_⟩
  have he : Positive.Local.Flow.labels i j = Γ (i, j) := by cases i <;> cases j <;> rfl
  rw [he, ← h]
  simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, and_assoc]

end GroupOptimization.CongruencySubmodular
