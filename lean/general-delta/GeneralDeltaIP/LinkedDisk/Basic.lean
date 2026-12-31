import GeneralDeltaChallenges.LinkedDisk
import GeneralDeltaIP.ExteriorDisk.Results
import GeneralDeltaIP.CyclicSample.Results
import GeneralDeltaIP.SquareTestFinish.Results

/-! # Every sampled cyclic table occurs at a square -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem edgeTestOf (run : Trace) : EdgeTest := by
  intro J n f
  funext x
  unfold test around
  congr 1
  funext j
  rw [Function.comp_apply,(cyclicReading _).2.1,run]

theorem testSamplesOf (capture : Observe) (edgeEq : EdgeTest) : TestSamples := by
  intro E _ n m k T sq W H D v coord rows u
  obtain ⟨p,grp,small⟩ := sq u
  let f := select (fun i : D ↦ H (v i.val)) u
  have sub : Set.range (Subtype.val : D → E) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact i.property
  have seen : observe (restrictTo p T) D Subtype.val = rim f :=
    inspectRim T W H D v Subtype.val u p coord rows sub grp
  have part := capture _ edges (Grid.difference (m+1)) D Subtype.val
    (derivative (4*m+3) ∘ f) seen
  rw [edgeEq (n := m) f] at part
  exact inheritFlags _ _ part _ small

theorem diskTablesOf (sample : TestSamples) : LinkedTest.DiskTables := by
  intro k
  obtain ⟨c,testSquare⟩ := SquareTest.perimeter k
  obtain ⟨b,s,reduce⟩ := sampleBoth c
  let m := s+2
  refine ⟨b,m,by omega,?_⟩
  intro E _ n T size inv free sq
  let W := domain (dual T)
  obtain ⟨H,coord⟩ := putCoordinates T (cyclic n) (derivative n)
    (cyclicTranspose n).1 (cyclicReading n).2.1 (cycleLaws n).1 inv free
  refine ⟨W,H,_,coord,?_⟩
  intro D base
  choose! v mem unit using (onUnits W D).mp base.2
  have idn : IdentityRows W D v := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  apply diskBasis W H D v b idn
  apply reduce (m := 4*m+3) (by omega) size
  intro u
  exact testSquare _ (sample T sq W H D v coord idn u)

theorem diskRepairOf (tables : LinkedTest.DiskTables) (small : Short) : DiskRepair := by
  intro k
  obtain ⟨b,m,pos,tests⟩ := tables k
  refine ⟨max (repairCost (threshold b)) (4*m+3),m,pos,?_⟩
  intro E _ n T inv free sq
  by_cases size : 4*m+3 ≤ n
  · obtain ⟨W,H,d,coord,alt⟩ := tests T size inv free sq
    rcases eitherRepair T W H (cyclic n) d b inv coord alt with
      ⟨Q,even,pair,cost⟩ | ⟨Q,even,pair,cost⟩
    · exact .inl ⟨Q,even,pair,cost.trans (le_max_left _ _)⟩
    · exact .inr ⟨Q,even,pair,cost.trans (le_max_left _ _)⟩
  obtain ⟨Q,even,pair,cost⟩ := small T
  rw [Fintype.card_fin] at cost
  exact .inl ⟨Q,even,pair,cost.trans (le_trans (by omega) (le_max_right _ _))⟩

end GroupOptimization.GeneralDeltaIP.LinkedTest
