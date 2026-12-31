import GeneralDeltaIP.UnitRadius.Geometry
import GeneralDeltaIP.UnitHeight.Results
import GeneralDeltaIP.UnitPeaks.Results

/-!
# A bounded all-ones packing forces bounded radius

Every live literal lies near a positive terminal or the reverse of
one. Apply the diameter bound both to routes towards a unary and
to walks joining opposite literals.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

theorem unitRadius : UnitRadius := by
  intro c
  obtain ⟨K,diam⟩ := mirrorDiameter (c+1) (2*c)
  refine ⟨K+1,K,?_⟩
  intro N h A V _ D T B rep gr word pack
  obtain ⟨p,level⟩ := rep.levels gr word
  obtain ⟨C,size,cover⟩ := peakCover D B p rep.1 gr level
    (unitHeight D T B p rep gr level pack) (unitPeaks D T B p rep gr level pack)
  have short := diam D.graph C size cover
  refine ⟨Wiring.ground_of_diameter gr short,?_⟩
  rintro ⟨_,v,nv,n,_,path⟩
  exact ⟨v,nv,short n _ _ path⟩

end GroupOptimization.GeneralDeltaIP.Gain
