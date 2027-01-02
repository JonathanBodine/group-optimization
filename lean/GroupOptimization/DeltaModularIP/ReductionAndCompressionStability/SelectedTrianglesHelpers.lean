import GroupOptimization.DeltaModularIP.Defs

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

theorem selectedTriangles_aux_proj (U : BinarySpace E) (R : Set E) (t : Fin 3 → R) :
    Triangle (proj U R) t ↔ Binary.Triangle U (Subtype.val ∘ t) := by
  have eq (a b c : ZMod 2) :
      (∃ y ∈ proj U R, y (t 0) = a ∧ y (t 1) = b ∧ y (t 2) = c) ↔
      ∃ x ∈ U, x (t 0) = a ∧ x (t 1) = b ∧ x (t 2) = c := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      exact ⟨x, hx, h⟩
    rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h⟩
  constructor
  · intro h
    exact ⟨Subtype.val_injective.comp h.1, fun a b c ↦ (eq a b c).symm.trans (h.2 a b c)⟩
  intro h
  exact ⟨fun _ _ e ↦ h.1 (congrArg Subtype.val e), fun a b c ↦ (eq a b c).trans (h.2 a b c)⟩

end GroupOptimization.DeltaModularIP.Reduction
end
