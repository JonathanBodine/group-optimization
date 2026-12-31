import GeneralDeltaIP.PathBlockCover.Basic
import GeneralDeltaIP.PathBlocks.Results
import GeneralDeltaIP.PathCubeCover.Results

/-! # A two-fiber cover for a pair of inner blocks -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset

theorem blockCover : BlockCover := by
  intro r n k p D P X a c f draw A hA B hB ne
  obtain ⟨_,_,live,apart,_,_⟩ := partition D P
  have dis := apart A hA B hB ne
  obtain ⟨v,left⟩ := face draw A hA B dis
  obtain ⟨u,right⟩ := face draw B hB A dis.symm
  exact ⟨u,v,PathCube.cover draw.shape (subset_univ _) (subset_univ _)
    (live A hA) (live B hB) dis v u left right⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
