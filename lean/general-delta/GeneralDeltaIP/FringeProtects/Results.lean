import GeneralDeltaChallenges.FringeEdit
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Replication.Read

/-! # Agreement in both polarities off a protected fringe -/

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Binary Relations Replication PartialDevice
open scoped Classical

theorem protects : Protects := by
  intro E _ U S B sub safe A dis
  constructor
  · exact copies_comp U Subtype.val Subtype.val
  rw [← copies_comp]
  change project (dual (project U S)) A = project (project (dual U) S) A
  apply le_antisymm
  · rw [dual_project]
    exact project_mono (sectionSpace_le_project _ _) _
  rw [← dual_sectionSpace (project U S) A]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  apply mem_dual.mpr
  intro w hw
  obtain ⟨_,⟨x,hx,rfl⟩,off,rfl⟩ := mem_sectionSpace.mp hw
  have lifted := safe x hx fun j hj ↦
    congrFun off ⟨⟨j,sub hj⟩,fun hit ↦ Set.disjoint_left.mp dis hit hj⟩
  have zero : restrictCoords (ZMod 2) Sᶜ (S.indicator x) = 0 :=
    funext fun i ↦ Set.indicator_of_notMem (show i.val ∉ S from i.property) x
  have same : restrictCoords (ZMod 2) S (S.indicator x) = restrictCoords (ZMod 2) S x :=
    funext fun i ↦ Set.indicator_of_mem i.property x
  have eq := mem_dual.mp hz _ lifted
  rw [dotProduct_comm,dotProduct_restrictCoords S _ _ zero,same,
    dotProduct_restrictCoords A _ _ off,dotProduct_comm] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Fringe
