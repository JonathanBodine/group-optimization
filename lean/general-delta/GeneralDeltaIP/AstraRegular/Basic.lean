import GeneralDeltaChallenges.AstraRegularBasic
import GeneralDeltaIP.Paper2.Metric
import GeneralDeltaIP.Paper3.FlagWidth
import GeneralDeltaIP.Glue.Results
import GeneralDeltaIP.FlagConcat.Results
import GeneralDeltaIP.FlagLaws.Results
import GeneralDeltaIP.FlagTangle.Results
import GeneralDeltaIP.TangleClosure.Results
import GeneralDeltaIP.LinearWidth.Restrict

/-! # Basic laws for binary spaces and reduction -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Saturation Cap Module Paper.S3 GroupOptimization.GeneralDeltaIP.Flag

theorem OnLabels.minor {E F : Type} {U : Submodule (ZMod 2) (E → ZMod 2)}
    {V : Submodule (ZMod 2) (F → ZMod 2)} {f : F → E} (h : OnLabels U V f) :
    Minor U V := by
  induction h with
  | refl => exact .refl
  | proj _ S ih => exact ih.project S
  | sect _ S ih => exact ih.sectionSpace S

theorem cutRestriction : CutRestriction := by
  classical
  intro E F _ inst U V f chain X
  induction chain with
  | refl => exact le_rfl
  | @proj F V f h S ih =>
    have := h.minor.finite
    let := Fintype.ofFinite F
    exact (cutOrder_project_le V S (f ⁻¹' X)).trans ih
  | @sect F V f h S ih =>
    have := h.minor.finite
    let := Fintype.ofFinite F
    exact (cutOrder_section_le V S (f ⁻¹' X)).trans ih

theorem sumClosure : SumClosure := fun h k ↦ h.directSum k

theorem basic : Basic := by
  refine ⟨Paper.S2.metricLaws, sumClosure, cutRestriction, Flag.dual_eq, concat, monotonicity, ?_⟩
  intro E _ U
  exact ⟨fun h ↦ h.dual,regularDistance_dual _,fun X ↦ cutOrder_dual U X,fun _ h ↦
    ⟨h.regular,h.regularDistance_le⟩⟩

theorem reduction : Reduction := by
  refine ⟨Paper.S2.saturatedDuality,valuationLaws,?_⟩
  intro E I _ L
  refine ⟨fun eq ↦ regular_modTwo_of_atMost_one (rho_le_iff.mp eq.le),?_⟩
  intro b
  refine ⟨binaryBasis b,fun i e ↦ ?_⟩
  rw [binaryBasis_apply]
  rfl

theorem drop : Drop := ⟨valuationDrop,cut_bound⟩

theorem sums : Sums :=
  ⟨sumClosure,edgeGluing,triangleGluing,fun h i ↦ h.parallelExtension i⟩

theorem smallCuts : SmallCuts := ⟨orientation,tangleClosure⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular
