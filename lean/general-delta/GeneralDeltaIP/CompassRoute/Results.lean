import GeneralDeltaChallenges.CompassRoute
import GeneralDeltaIP.CompassRead.Results
import GeneralDeltaIP.CompassGround.Results
import GeneralDeltaIP.CompassVisible.Results
import GeneralDeltaIP.PartialDeviceFringe.Results
import GeneralDeltaIP.RationalWallRoute.Results

/-! # The output of the first compression for a selected region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

open Block Device

theorem regionReadings : RegionReadings := by
  intro M I J V _ _ _ _ a b X j A P D T reg sh
  refine ⟨groundCost _ _ _ _ _ ?_, (readings _ _ _ _ _).mp
    (regionVisible a b X j A P D T reg sh)⟩
  change T.map (marks I X) ≤ _
  rw [sh.1]
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨u,rfl⟩

theorem realize : Realize := by
  intro Q E _ U h r chosen
  obtain ⟨F,M,C,_,_,_,R,L,i,t,s,f,X,inj,⟨W,Z,pol,dist,agr⟩,turn,clean,showing,
    J,V,_,_,a,b,j,A,P,D,graph,reg,small,geom⟩ := chosen
  obtain ⟨I,_,T,step,sh⟩ := applyQuotient t s f R L U W Z h X i clean showing turn pol dist inj agr
  rw [graph] at sh
  obtain ⟨cost,out⟩ := regionReadings a b _ j A P D T reg sh
  refine ⟨I ⊕ ↥(s ⁻¹' X),inferInstance,T,_,step,cost.trans small,J,Option A,inferInstance,
    inferInstance,atEdge I j,point A a j,point A b j,none,_,Sum.inr_injective.comp reg.simple,
    ?_,geom,?_⟩
  · simp
  simpa only [boundary,Set.singleton_union] using out

theorem beginFromGraph : Begin := by
  intro Q draw d p g set a b c ha hb hc need
  obtain ⟨H,r₁,all⟩ := draw d p g set a b c ha hb hc need
  refine ⟨H,r₁,?_⟩
  intro r hr E _ L test given
  obtain ⟨h,small,found⟩ := all r hr L test given
  exact ⟨h,small,realize Q _ _ _ found⟩

theorem route : Route :=
  fun Q draw ↦ RationalWall.route _ (beginFromGraph Q draw)

end GroupOptimization.GeneralDeltaIP.Compass
