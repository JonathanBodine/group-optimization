import GeneralDeltaChallenges.WallStart
import GeneralDeltaIP.WallGeometry.Results
import GeneralDeltaIP.WallRoute.Basic
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Saturation.Duality
import GeneralDeltaIP.Minimum.Family

/-! # Starting the compression argument in either wall polarity

A patch supplies a grid minor of the whole space. The exact wall
extracted from it may lie in the dual, which preserves the hypotheses
and can be absorbed into the initial choice of polarity.
-/

namespace GroupOptimization.GeneralDeltaIP.Wall

open Binary Cap Saturation Device

theorem dualTest : DualTest := by
  rintro E _ D p g L ⟨cap,cuts,left,right⟩
  rw [Test,rho_dual,modTwo_dual,dual_dual]
  exact ⟨cap,cuts.dual,right,left⟩

theorem dualStep : DualStep := by
  rintro E M _ U V h ⟨C,inst,t,s,Y,W,Z,f,fr,pol,edit,real,eq⟩
  refine ⟨C,inst,t,s,Y,W,Z,f,fr,?_,edit,real,eq⟩
  rw [Polarity,dual_dual] at pol
  exact pol.symm

theorem startAtWall : StartAtWall := by
  intro P start D p g cfg need
  obtain ⟨H,r,beginning⟩ := start D p g cfg need
  obtain ⟨n,draw⟩ := wallCap D p (r+2) (by omega)
  refine ⟨H,n,?_⟩
  rintro E _ L test ⟨S,_,grid⟩
  have minor := (Minor.refl.has.project S).trans grid
  rcases draw L test.1 test.2.2.2 minor with direct | opposite
  · exact beginning L test direct
  have first := beginning (dual L) (dualTest D p g L test)
  rw [modTwo_dual] at first
  obtain ⟨h,le,M,inst,V,W,step,edit,pattern⟩ := first opposite
  exact ⟨h,le,M,inst,V,W,dualStep _ _ _ step,edit,pattern⟩

theorem fromWall : FromWall :=
  fun P start finish ↦ exclusion (combine P (startAtWall P start) finish)

end GroupOptimization.GeneralDeltaIP.Wall
