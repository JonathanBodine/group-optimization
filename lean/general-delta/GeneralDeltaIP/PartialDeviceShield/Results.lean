import GeneralDeltaChallenges.PartialDeviceFringe
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Replication.Read

/-! # Agreement away from a shielding fringe -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Relations Replication
open scoped Classical

/-- An equation on the retained coordinates can be tested against
supported words there. The shield allows these tests with zero exterior. -/
theorem shielded : Shielded := by
  rintro E I _ _ U Z B ⟨proj,lift⟩ S dis
  constructor
  · rw [← proj]
    exact copies_comp Z Sum.inr Subtype.val
  change project (dual U) S = _
  rw [← dual_sectionSpace]
  apply le_antisymm
  · rw [dual_sectionSpace]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨Sum.elim (0 : Bits I) x,mem_dual.mpr ?_,rfl⟩
    intro y hy
    rw [dotProduct,Fintype.sum_sum_type]
    change phys I E y ⬝ᵥ 0 + marks I E y ⬝ᵥ x = 0
    rw [dotProduct_zero,zero_add]
    exact mem_dual.mp hx _ (proj ▸ (show marks I E y ∈ Z.map (marks I E) from ⟨y,hy,rfl⟩))
  rintro _ ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  intro x hx
  obtain ⟨w,hw,zero,rfl⟩ := mem_sectionSpace.mp hx
  have lifted := lift w hw fun j hj ↦
    congrFun zero ⟨j,fun hit ↦ Set.disjoint_left.mp dis hit hj⟩
  have eq := mem_dual.mp hy _ lifted
  rw [dotProduct_comm,dotProduct,Fintype.sum_sum_type] at eq
  change phys I E y ⬝ᵥ 0 + marks I E y ⬝ᵥ w = 0 at eq
  rw [dotProduct_zero,zero_add,dotProduct_restrictCoords S _ _ zero,dotProduct_comm] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.PartialDevice
