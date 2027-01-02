import GroupOptimization.DeltaModularIP.Shared.Compass.Route
import GroupOptimization.DeltaModularIP.Shared.Compass.Visible
import GroupOptimization.DeltaModularIP.Shared.PartialDevice.Preserve

/-! # The output of the first compression for a selected region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice Clique

variable {E F M I J V : Type} {U Z : Space E} {A B P D : Set V} {X : Set M}
    {i : J → E} {a b : J → V}

open Block Device

theorem regionReadings :
    ∀ {M I J V : Type} [Fintype M] [Fintype I] [Fintype J] [Fintype V]
      (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) (T : Relations.Rel I X),
      Region a b X j A P D → Shares (LinearMap.range (cuts a b)) X T →
        distance T (reduced T a b D) ≤ D.ncard ∧
        Reads (reduced T a b D) (atEdge I j) (point A a j) (point A b j) (boundary A P) := by
  intro M I J V _ _ _ _ a b X j A P D T reg sh
  refine ⟨groundCost _ _ _ _ _ ?_, (readings _ _ _ _ _).mp
    (regionVisible a b X j A P D T reg sh)⟩
  change T.map (marks I X) ≤ _
  rw [sh.1]
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨u,rfl⟩

theorem realize :
    ∀ Q : Geometry, ∀ {E : Type} [Fintype E] (U : Space E) (h r : ℕ), Found (@Q) U h r →
      ∃ (I : Type) (_ : Fintype I) (T W : Space I), Step U T h ∧
        distance T W ≤ h ∧ Displayed (@Q) W r := by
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

theorem beginFromGraph :
    ∀ Q : Geometry, Draw (@Q) → RationalWall.First (@Displayed (@Q)) := by
  intro Q draw d p g set a b c ha hb hc need
  obtain ⟨H,r₁,all⟩ := draw d p g set a b c ha hb hc need
  refine ⟨H,r₁,?_⟩
  intro r hr E _ L test given
  obtain ⟨h,small,found⟩ := all r hr L test given
  exact ⟨h,small,realize Q _ _ _ found⟩

end GroupOptimization.DeltaModularIP.Shared.Compass

end
