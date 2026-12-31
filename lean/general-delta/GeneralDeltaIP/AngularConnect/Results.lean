import GeneralDeltaChallenges.AngularTube
import GeneralDeltaIP.AngularSector.Results
import GeneralDeltaIP.AngularCross.Results
import GeneralDeltaIP.AngularAtlas.Results
import GeneralDeltaIP.AngularBridge.Results

/-! # Simultaneous connections in the sectors of an annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Angular

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Journey PairRepair Transport

variable {E V F I J K M X Y Z : Type} {d h m n t k l r b : ℕ}

theorem sectors : Sectors := sectorsOf openFace

theorem crossing : Crossing := crossingOf bridgeCut

theorem connectOf (distinct : Distinct) (avoid : Avoid) (separate : Separate) :
    Connect := by
  intro E V F _ _ _ m n a b p y c d q r chart big Q R ring
  choose f good using sectors chart Q
  choose C ok using fun i ↦ crossing chart Q R ring i (f i) (good i) (distinct big i).1
  have stays := fun i ↦ avoid (good i) (ok i)
  refine ⟨C,fun i ↦ (stays i).1,fun i ↦ (ok i).tied.more (Set.subset_univ _),?_,
    fun i ↦ (ok i).start,?_,fun i ↦ (stays i).2⟩
  · intro i j ne
    exact separate chart big Q.dis ne (good i) (good j) (ok i) (ok j)
  intro i
  obtain ⟨x,hx,z,hz,⟨e,he,edge⟩,_⟩ := (ok i).last
  refine ⟨x,hx,z,⟨?_,hz⟩,e,Set.mem_univ _,edge⟩
  rcases edge with ⟨_,rfl⟩|⟨rfl,_⟩
  · exact he.1.2
  · exact he.1.1

end GroupOptimization.GeneralDeltaIP.Angular
