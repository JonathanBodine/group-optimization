import Challenges.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Grid.Count

namespace GroupOptimization.DeltaModularIP

variable {K E F : Type} [Field K]

/-- A sequence of projections, sections and relabellings can be performed with one
pin set followed by an injective reading of the remaining coordinates. -/
theorem coordinateMinor_iff_hasMinor (L : Submodule K (E → K)) (V : Submodule K (F → K)) :
    CoordinateMinor L V ↔ Shared.HasMinor L V := by
  constructor
  · rintro ⟨Y,f,rfl⟩
    exact (Shared.Minor.refl.has.sectionSpace Yᶜ).read_inj f.injective
  intro h
  obtain ⟨Y,f,inj,off,rfl⟩ := (Shared.Grid.readMinor L V).mp h
  refine ⟨Y,⟨fun i ↦ ⟨f i,off i⟩, fun _ _ eq ↦ inj (congrArg Subtype.val eq)⟩,?_⟩
  rw [sect,compl_compl,proj,← Submodule.map_comp]
  rfl

end GroupOptimization.DeltaModularIP
