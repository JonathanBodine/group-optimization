import GroupOptimization.DeltaModularIP.Defs

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.2), boundary space. The cut order is the rank sum minus
the dimension of V and is the dimension of the intersection of the two spans. -/
theorem boundarySpace [Fintype E] (V : BinarySpace E) (X : Set E) :
    conn V X = r V X + r V Xᶜ - finrank (ZMod 2) V ∧
    conn V X = finrank (ZMod 2) (bd V X) := by
  let f := fun S : Set E ↦ (read (ZMod 2) (Subtype.val : S → E)).comp V.subtype
  have rank (S : Set E) : finrank (ZMod 2) (columnSpan V S) = r V S := by
    rw [columnSpan, LinearMap.finrank_range_dualMap_eq_finrank_range,
      LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have ker : LinearMap.ker (f X) ⊓ LinearMap.ker (f Xᶜ) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨h, h'⟩
    apply Subtype.ext
    funext e
    by_cases he : e ∈ X
    · exact congrFun (LinearMap.mem_ker.mp h) ⟨e, he⟩
    exact congrFun (LinearMap.mem_ker.mp h') ⟨e, he⟩
  have full : columnSpan V X ⊔ columnSpan V Xᶜ = ⊤ := by
    unfold columnSpan
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← Subspace.dualAnnihilator_inf_eq,
      ker, Submodule.dualAnnihilator_bot]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (columnSpan V X) (columnSpan V Xᶜ)
  rw [full, finrank_top, Subspace.dual_finrank_eq, rank, rank] at dim
  refine ⟨conn_eq V X, (conn_eq V X).trans ?_⟩
  change r V X + r V Xᶜ - finrank (ZMod 2) V = _
  rw [← dim, Nat.add_sub_cancel_left]
  rfl

end GroupOptimization.DeltaModularIP.Reduction
end
