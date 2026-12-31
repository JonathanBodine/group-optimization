import GeneralDeltaChallenges.WallRegionBands
import GeneralDeltaIP.WallRegionReflect.Results
import GeneralDeltaIP.WallRegionDisk.Results
import GeneralDeltaIP.WallRegionPanel.Results
import GeneralDeltaIP.BrickSizes.Results

/-! # Every physical piece has a mark -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Block
open scoped Classical

theorem everyPiece : EveryPiece := by
  intro a m t P M _ L z s f model large
  refine Set.Subset.antisymm ?_ (reflect L z s f model.clean model.shows).uses
  rintro _ ⟨e,rfl⟩
  by_contra miss
  -- A missing mark gives the zero mask on the quotient. Its preimage
  -- would split off a nonempty piece of the entire connected panel.
  have mask : Mask (L.map f) (s ⁻¹' Set.univ) (s ⁻¹' {z e}) := by
    intro x _
    refine ⟨0,(L.map f).zero_mem,?_⟩
    intro i _
    exact (Set.indicator_of_notMem (show i ∉ s ⁻¹' {z e} from fun h ↦ miss ⟨i,h⟩) x).symm
  have same := (QuotientDevice.both L z s f model.shows).1
  have lift := (sameMask _ _ _ _ same Set.univ {z e}).mpr mask
  rw [Set.preimage_univ] at lift
  have whole := universal a m t P L large model.polarity
  rcases whole.2 (fiber z (z e)) lift with full | empty
  · have side : 100 ≤ 12*t - 1 := by omega
    have count := Brick.complement (12*t) P.lengths P.steps (fiber z (z e)) 0
      (exactSteps a m t P).1 (model.small (z e)).2
      (lt_of_lt_of_le (by decide : Brick.allowance 10 + 0 < 100*100)
        (Nat.mul_le_mul side side))
    have eq : fiber z (z e) = Set.univ := Set.Subset.antisymm (Set.subset_univ _) full
    simp [eq] at count
  exact empty (Set.mem_univ e) rfl

end GroupOptimization.GeneralDeltaIP.WallRegion
