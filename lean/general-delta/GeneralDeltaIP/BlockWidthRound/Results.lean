import GeneralDeltaChallenges.BlockWidth
import GeneralDeltaIP.DeviceCut.Results

/-! # Rounding a separation to whole blocks -/

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Device Pair Function Relations

/-- The majority assignment for one shore separates its forced blocks
from those forced by any disjoint set. -/
theorem triangles : Triangles := by
  intro M C s V shape A B dis
  obtain ⟨X,left,right⟩ := majority s V shape A
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,sx,i,hi,rfl⟩ ⟨y,hy,sy,j,hj,eq⟩
  have inside : s i ∈ X := left x hx sx hi
  have away : support y ⊆ Aᶜ := fun _ h ↦ fun hit ↦ Set.disjoint_left.mp dis hit (sy h)
  exact right y hy away hj (show s j ∈ X from eq.symm ▸ inside)

/-- Rounding preserves all supported words on either side, so the sum
of the two supported subspaces can only grow. -/
theorem round : Round := by
  intro M C _ s V consistent A
  let X := s ⁻¹' Forces s V A
  have left : onSet V A ≤ onSet V X := by
    intro x hx
    obtain ⟨mem,sub⟩ := mem_onSet.mp hx
    exact mem_onSet.mpr ⟨mem,fun i hi ↦ ⟨x,mem,sub,i,hi,rfl⟩⟩
  have right : onSet V Aᶜ ≤ onSet V Xᶜ := by
    intro y hy
    obtain ⟨mem,sub⟩ := mem_onSet.mp hy
    refine mem_onSet.mpr ⟨mem,fun j hj hit ↦ ?_⟩
    exact Set.disjoint_left.mp (consistent A Aᶜ disjoint_compl_right) hit
      ⟨y,mem,sub,j,hj,rfl⟩
  have sub : Cuts.sides V A ≤ Cuts.sides V X := sup_le_sup left right
  have := Submodule.finrank_mono sub
  have := Cuts.rank V A
  have := Cuts.rank V X
  change Binary.cutOrder V X ≤ _
  omega

end GroupOptimization.GeneralDeltaIP.BlockWidth
