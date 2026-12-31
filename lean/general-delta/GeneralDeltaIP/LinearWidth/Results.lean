import GeneralDeltaIP.LinearWidth.Order
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.Minors.Basic

/-! # Linear width under relabelling and iterated coordinate minors -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Replication

variable {K ι κ : Type} [Field K] [u : Fintype ι] [v : Fintype κ]

private theorem width_le_equiv (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    linearWidth (copies U e) ≤ linearWidth U :=
  linearWidth_le_of_cuts e e.injective (fun S ↦ (cutOrder_equiv e U S).le)

theorem Binary.linearWidth_equiv (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    linearWidth (copies U e) = linearWidth U := by
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  refine le_antisymm (width_le_equiv e U) ?_
  simpa only [copies_leftInverse _ hr] using width_le_equiv e.symm (copies U e)

theorem Minor.linearWidth_le {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}
    (h : Minor U V) : linearWidth V ≤ linearWidth U := by
  revert v
  induction h with
  | refl =>
    intro v
    obtain rfl := Subsingleton.elim v u
    exact le_rfl
  | @project κ V h S ih =>
    intro v
    have := h.finite
    let := Fintype.ofFinite κ
    exact (linearWidth_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    intro v
    have := h.finite
    let := Fintype.ofFinite κ
    exact (linearWidth_section_le V S).trans ih

theorem Binary.linearWidthProperties : LinearWidthProperties :=
  fun U ↦ ⟨linearAtMost_linearWidth U,linearWidth_le_card U,linearWidth_dual U,
    fun e ↦ linearWidth_equiv e U,
    fun S X ↦ ⟨cutOrder_project_le U S X,cutOrder_section_le U S X⟩,
    fun _ h ↦ h.linearWidth_le,linearWidth_bisect U⟩

end GroupOptimization.GeneralDeltaIP
