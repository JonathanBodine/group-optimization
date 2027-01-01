import GeneralDeltaChallenges.AstraDiskBoundaries
import GeneralDeltaIP.Paper3.BoundaryResults
import GeneralDeltaIP.Paper3.Configurations
import GeneralDeltaIP.AngularFinish.Results
import GeneralDeltaIP.ReturnCut.Results
import GeneralDeltaIP.ExteriorCost.Results
import GeneralDeltaIP.RepairDisk.Results

/-! # Uniform bounds with the two polarities tracked separately -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Matrix Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3
open scoped Classical

theorem rootedCylinder : RootedCylinder := ⟨Angular.tube,Boundary.rootedGrid⟩

theorem costConverse : CostConverse := by
  intro e
  obtain ⟨k,bound⟩ := Laminar.converse e
  refine ⟨k,?_⟩
  intro J _ n f
  obtain ⟨vertex,gap⟩ := bound _ _ _ _ _ (rimCoordinates f)
  let v := fun j : J ↦ (Pi.single j 1 : Bits J)
  have unit : IdentityRows ⊤ univ v := by
    refine ⟨⟨fun z _ hz ↦ funext fun j ↦ hz j trivial,
      fun y ↦ ⟨y,trivial,fun _ _ ↦ rfl⟩⟩,?_⟩
    intro i _
    exact ⟨trivial,fun j _ ↦ by simp [v,Pi.single_apply]⟩
  have eq : rowMap f ∘ v = f := by
    funext j i
    change (Pi.single j 1 : Bits J) ⬝ᵥ (fun k ↦ f k i) = f j i
    rw [single_dotProduct,one_mul]
  constructor
  · intro h
    have rows := vertex h univ unit.1 v unit
    change editRows (derivative n ∘ (rowMap f ∘ v)) univ k at rows
    rwa [eq] at rows
  intro h
  have tree := gap h univ unit.1 v unit
  rwa [eq] at tree

theorem boundaryTransport : BoundaryTransport :=
  ⟨⟨eitherRepair,costConverse⟩,⟨Transport.annularTransfer,Transport.minorBounds⟩,
    diskJoin,vertexJoin⟩

private theorem raiseCost {E M : Type} [Fintype M] {T : Relations.Rel E M}
    {r e : ℕ} (h : repair T r) (le : r ≤ e) : repair T e := by
  obtain ⟨R,even,gen,cost⟩ := h
  exact ⟨R,even,gen,cost.trans le⟩

theorem linkedBoundary : LinkedBoundary := by
  intro k
  obtain ⟨e,m,hm,price⟩ := ReturnTest.uniform k
  refine ⟨max e (4*(m+1)),m,hm,le_max_right _ _,?_,?_,?_⟩
  · intro E M I V _ _ _ T a b u shift free small fan
    exact raiseCost (price.fan T (.inr ⟨I,V,inferInstance,a,b,u,shift,free,small,fan⟩))
      (le_max_left _ _)
  · intro E _ d T
    simpa using LinkedTest.short T
  · rintro E I V _ _ _ d T a b u shift free small _ ⟨F,_,n,k,y,c,f,q,r,A,atlas,nest,fences,paths,large⟩
    have link := Angular.disk atlas (t := m) A nest fences paths large
    exact (price.disk T ⟨shift,free,I,V,inferInstance,a,b,u,small,link⟩).imp
      (fun h ↦ raiseCost h (le_max_left _ _)) (fun h ↦ raiseCost h (le_max_left _ _))

theorem configurationBound : ConfigurationBound := by
  intro k
  obtain ⟨N,b,disk⟩ := Rings.joins k
  obtain ⟨M,c,levels⟩ := Terrace.joins k
  refine ⟨2*N+M+2,b+c,by omega,?_⟩
  intro n hn E _ W S flags
  constructor
  · intro plane
    obtain ⟨Z,join,h⟩ := disk W S (Paper.S3.Plane.placed plane (by omega)) flags
    exact ⟨Z,join,h.imp (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
  rintro ⟨m,rfl,placed⟩
  obtain ⟨Z,join,h⟩ := levels W S placed (by omega) flags
  exact ⟨Z,join,by omega⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
