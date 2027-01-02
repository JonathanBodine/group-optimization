import GroupOptimization.DeltaModularIP.Shared.PairRepair.RepairProduct

/-! # A width join from a bound on either interface rank -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

theorem rankJoin :
    open Block in
    open Compass Device GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (t w : ℕ),
      Interface U S t → w < branchWidth (project U S) → w < branchWidth (project U Sᶜ) →
      WidthJoin U (repairCost t) w := by
  rintro E _ _ S t w ⟨I,_,n,a,b,p,R,right,inv,rfl,vertex | ⟨disk,gap⟩⟩ wide wider
  · have even := (coeffBasics R Sᶜ).2.1 inv
    obtain ⟨W,join,cost⟩ := vertexJoin a b p S R _ right (evenRepair _ _ even vertex)
    exact ⟨_,W,S,.inr rfl,cost,join,wide,wider⟩
  · have even : EvenMarks (gaps R (cyclic n)) := by
      rintro _ ⟨x,_,rfl⟩
      exact (cycleLaws n).2.1 (marks E _ x)
    obtain ⟨W,join,cost⟩ := diskJoin a b S n p R _ disk right (evenRepair _ _ even gap)
    exact ⟨_,W,S,.inl rfl,cost,join,wide,wider⟩

theorem toSecond :
    open Block in
    open Compass Device GroupOptimization.DeltaModularIP.Shared.Flag in
    Locate → SecondCompression := by
  intro locate k
  obtain ⟨t,search⟩ := locate k
  refine ⟨repairCost t,?_⟩
  intro w pos
  obtain ⟨r,find⟩ := search w pos
  refine ⟨r,?_⟩
  intro E _ W flags display
  obtain ⟨I,_,Z,S,compress,left,right,bound⟩ := find W flags display
  exact ⟨I,inferInstance,Z,compress,rankJoin Z S t w bound left right⟩

end GroupOptimization.DeltaModularIP.Shared.PairRepair

end
