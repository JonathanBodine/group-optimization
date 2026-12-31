import GeneralDeltaChallenges.CliqueCellLimit
import GeneralDeltaIP.LinearWidth.Restrict
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.CellOrder.Cut

/-! # Cut order under retaining a clique and enlarging a cell kernel -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Block Replication
open scoped Classical

theorem minorOrder : MinorOrder := by
  rintro E _ U n q P ⟨inj,disj,eq⟩ S
  let f : Edge n → ↥(Pᶜ : Set E) := fun j ↦
    ⟨q j, Set.disjoint_left.mp disj (Set.mem_range_self j)⟩
  have hf : Function.Injective f := fun _ _ h ↦ inj (congrArg Subtype.val h)
  let e := Equiv.ofInjective f hf
  let X : Set ↥(Pᶜ : Set E) := Subtype.val ⁻¹' S
  have he : copies (project (sectionSpace U Pᶜ) (Set.range f)) e = gradient n := by
    rw [← eq, copies, project, sectionSpace, project, compl_compl, copies, center,
      ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [← he]
  exact (cutOrder_equiv e _ (Subtype.val ⁻¹' X)).le.trans
    ((cutOrder_project_le _ (Set.range f) X).trans (cutOrder_section_le U Pᶜ S))

theorem cellOrder : CellOrder := by
  intro E C V _ _ U W A tag f b sub dist eq cells c
  let S := tag ⁻¹' {c}
  have hw : cutOrder W S ≤ 2 := by
    rw [← cutOrder_dual, eq]
    exact cells.cutOrder_le c
  have hp := (distance_project_le U W S).trans dist
  rw [distance_comm, distance_of_le (project_mono sub S)] at hp
  have hs := Submodule.finrank_mono (sectionSpace_mono sub S)
  have hu := cutOrder_add_finrank_sectionSpace U S
  have hw' := cutOrder_add_finrank_sectionSpace W S
  change cutOrder U S ≤ b + 2
  omega

end GroupOptimization.GeneralDeltaIP.Clique
