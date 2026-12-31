import GeneralDeltaChallenges.CapPrunePivot
import GeneralDeltaIP.CapPruneVector.Results
import GeneralDeltaIP.CapPruneStrict.Results
import GeneralDeltaIP.CapPruneDeviation.Results

/-! # A large-cap line witnessed by a surviving binary word -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Binary Cap Module Detour Saturation Block
open scoped Classical

theorem badLine : BadLine := by
  intro E _ L large
  obtain ⟨D,dim,dev⟩ := badVector L large
  exact ⟨D,dim,deviation _ dim dev⟩

/-- Pins on retained coordinates commute with projection, over either field. -/
private theorem pin_project {K E : Type} [Field K] (L : Submodule K (E → K)) (W : Set E)
    (Z : Set W) :
    project (L ⊓ LinearMap.ker (restrictCoords K (Subtype.val '' Z))) W =
      project L W ⊓ LinearMap.ker (restrictCoords K Z) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,zero⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact congrFun (LinearMap.mem_ker.mp zero) ⟨_,Set.mem_image_of_mem _ i.property⟩
  rintro ⟨⟨x,hx,rfl⟩,zero⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
  funext i
  obtain ⟨_,j,hj,rfl⟩ := i
  exact congrFun (LinearMap.mem_ker.mp zero) ⟨j,hj⟩

theorem pivot : Pivot := by
  intro E _ L W large full
  obtain ⟨Z,dim,cap⟩ := badLine (project L W) large
  let D := Subtype.val '' Z
  have witness : Witness L W D := by
    refine ⟨by rintro _ ⟨j,_,rfl⟩; exact j.property,?_⟩
    rw [pinned,show D = Subtype.val '' Z from rfl,pin_project]
    exact ⟨dim,cap⟩
  have nz : modTwo (pinned (project L W) Z) ≠ ⊥ := by
    rw [Ne,← Submodule.finrank_eq_zero,finrank_modTwo,dim]
    exact one_ne_zero
  obtain ⟨y,hy,live⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have read := pin_reduces (project L W) Z hy
  rw [(strict L W full).1,center,← pin_project] at read
  obtain ⟨x,hx,rfl⟩ := mem_project.mp read
  exact ⟨D,x,witness,hx,live⟩

end GroupOptimization.GeneralDeltaIP.CapPrune
