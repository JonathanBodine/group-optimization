import GeneralDeltaIP.Width.Balanced
import GeneralDeltaIP.Width.Relabel
import GeneralDeltaIP.LinearWidth.Restrict
import GeneralDeltaIP.Minors.Basic

/-! # Monotonicity of branch-width under projection and section -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι κ : Type} [Field K] [Fintype ι] {U : Submodule K (ι → K)}
  {V : Submodule K (κ → K)}

theorem branchWidth_project_le (U : Submodule K (ι → K)) (S : Set ι) :
    branchWidth (project U S) ≤ branchWidth U := by
  classical
  exact branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U)
    Subtype.val_injective (fun X ↦ cutOrder_project_le U S X))

theorem branchWidth_section_le (U : Submodule K (ι → K)) (S : Set ι) :
    branchWidth (sectionSpace U S) ≤ branchWidth U := by
  classical
  exact branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U)
    Subtype.val_injective (fun X ↦ cutOrder_section_le U S X))

theorem branchWidth_minor_le (h : Minor U V) : branchWidth V ≤ branchWidth U := by
  induction h with
  | refl => exact le_rfl
  | @project κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (branchWidth_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (branchWidth_section_le V S).trans ih

theorem branchProperties : BranchProperties := by
  refine ⟨?_, fun U g ↦ card_le_three_mul_of_controlled U g⟩
  intro K ι _ _ U
  exact ⟨branchAtMost_width U, branchWidth_le_card U, branchWidth_le_iff U, branchWidth_dual U,
    fun e ↦ branchWidth_equiv e U, fun _ h ↦ branchWidth_minor_le h, balanced_cut U⟩

end GroupOptimization.GeneralDeltaIP.Binary
