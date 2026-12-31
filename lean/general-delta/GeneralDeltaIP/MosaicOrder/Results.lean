import GeneralDeltaChallenges.MosaicTangle
import GeneralDeltaIP.LinearWidth.Restrict
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.GridRead.Results

/-! # Order bound on the surviving labels of a specified minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Replication

theorem readOrder : ReadOrder := by
  intro E I _ _ U P f inj off S
  let g : I → ↥(Pᶜ : Set E) := fun j ↦ ⟨f j,off j⟩
  have hg : Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  let e := Equiv.ofInjective g hg
  let X : Set ↥(Pᶜ : Set E) := Subtype.val ⁻¹' S
  have he : copies (project (sectionSpace U Pᶜ) (Set.range g)) e = pinRead U P f := by
    rw [pinRead,copies,project,sectionSpace,project,compl_compl,copies,
      ← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [← he]
  exact (cutOrder_equiv e _ (Subtype.val ⁻¹' X)).le.trans
    ((cutOrder_project_le _ (Set.range g) X).trans (cutOrder_section_le U Pᶜ S))

theorem ordinary {f : Cone n → E} (h : pinRead U P f = cone n) :
    pinRead U P (f ∘ Sum.inl) = gradient n := by
  have eq : pinRead U P (f ∘ Sum.inl) = copies (pinRead U P f) Sum.inl := by
    rw [pinRead,pinRead,copies_comp]
  rw [eq,h,cone,copies,← LinearMap.range_comp]
  rfl

end GroupOptimization.GeneralDeltaIP.Mosaic
