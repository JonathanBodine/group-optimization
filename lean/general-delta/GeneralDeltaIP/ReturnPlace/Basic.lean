import GeneralDeltaChallenges.ReturnPlace
import GeneralDeltaIP.ReturnCut.Results
import GeneralDeltaIP.DeviceExtract.Results
import GeneralDeltaIP.DeviceFeed.Results

/-! # Uniform experiment prices after one compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag Device

theorem pricesOf {e : ℕ} (price : Prices k e m) (le : h ≤ k) : Prices h e m := by
  constructor
  · intro E M _ _ U cut
    apply price.fan
    rcases cut with small | ⟨I,V,inst,a,b,p,inv,free,⟨L,out,cost⟩,fan⟩
    · exact Or.inl small
    · exact Or.inr ⟨I,V,inst,a,b,p,inv,free,⟨L,out,cost.trans le⟩,fan⟩
  · rintro E _ n U ⟨inv,free,I,V,inst,a,b,p,⟨L,out,cost⟩,disk⟩
    exact price.disk U ⟨inv,free,I,V,inst,a,b,p,⟨L,out,cost.trans le⟩,disk⟩

theorem compressionCost [Fintype E] [Fintype I] {W : Space E} {Z : Space I}
    (step : Compression W Z) : nonregularity Z ≤ nonregularity W := by
  obtain ⟨C,inst,t,s,Y,f,frame,give,rfl⟩ := Device.normalize W Z step
  exact Device.compressionFlags t s Y f frame W give

theorem locateOf (checked : StripTests) : ReturnTest.Locate := by
  intro place k
  obtain ⟨e,m,two,price⟩ := uniform k
  refine ⟨e,?_⟩
  intro s h large
  obtain ⟨w,test⟩ := checked s
  obtain ⟨r,find⟩ := place m s w h two large
  refine ⟨r,?_⟩
  intro E _ W flags display
  obtain ⟨I,fin,Z,S,compress,left,right,J,verts,n,a,b,p,T,supp,shift,free,eq,working⟩ :=
    find W display
  have localPrice := pricesOf price ((compressionCost compress).trans flags)
  exact ⟨I,fin,Z,S,compress,left,right,J,verts,n,a,b,p,T,supp,shift,free,eq,
    test localPrice a b p S T working⟩

end GroupOptimization.GeneralDeltaIP.ReturnTest
