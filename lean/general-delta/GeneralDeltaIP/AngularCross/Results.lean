import GeneralDeltaChallenges.AngularSector
import GeneralDeltaIP.AngularAtlas.Results
import GeneralDeltaIP.AngularSend.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Cutting a bridge from the product of the fence and sector potentials -/

namespace GroupOptimization.GeneralDeltaIP.Angular

open Relations WallGraph PairRepair

theorem crossingOf (bridgeCut : BridgeCut) : Angular.Crossing := by
  rintro E V F _ _ _ m n a b p y c d q r atlas Q R ⟨g,outer,inner,inside⟩ i f sector ne
  have atQ : (f * g) ∘ q = Pi.single i 1 := by
    change (f ∘ q) * (g ∘ q) = _
    rw [outer,mul_one,sector.atRim]
  have atR : (f * g) ∘ r = 0 := by
    change (f ∘ r) * (g ∘ r) = _
    rw [inner,mul_zero]
  have sends := closeFace atlas i (f * g) atQ atR
  obtain ⟨S,tied,left,right⟩ := follow a b _ _ _ sends
  have start (j) : p j ∈ tracks Q j := ⟨0,Q.start j⟩
  refine bridgeCut a b _ _ _ S (Q.dis ne) (tied.more ?_)
    ⟨_,start i,left⟩ ⟨_,start (after m i),right⟩
  intro e he
  by_cases same : f (c e) = f (d e)
  · change f (c e) * g (c e) + f (d e) * g (d e) ≠ 0 at he
    rw [← same] at he
    have bits : ∀ t x y : ZMod 2, t * x + t * y ≠ 0 → t = 1 ∧ x + y ≠ 0 := by decide
    obtain ⟨lit,hit⟩ := bits _ _ _ he
    exact .inl (.inl ⟨inside e hit,lit,same.symm.trans lit⟩)
  exact (sector.change e same).imp Or.inr id

end GroupOptimization.GeneralDeltaIP.Angular
