import GeneralDeltaIP.WallRegionAdmissible.Results
import GeneralDeltaIP.WallRegionSplit.Results
import GeneralDeltaIP.WallRegionBelt.Results
import GeneralDeltaIP.WallRegionPrimal.Results

/-! # Independence in both polarities between the two sides of a square annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem gap_disjoint {S T : Set P.Labels} {c : Site P.r} {u : ℕ} (gap : P.gap c u S T) :
    Disjoint (P.sites S) (P.sites T) ∧ Disjoint S T := by
  have dis : Disjoint (P.sites S) (P.sites T) := by
    refine Set.disjoint_left.mpr fun v hv ht ↦ gap.2 _ ht ?_
    have hit := gap.1 v hv
    unfold far within close at hit ⊢
    omega
  refine ⟨dis,Set.disjoint_left.mpr fun e he ht ↦ ?_⟩
  obtain ⟨v,hv⟩ := (located a m t P e).1
  rw [sites a m t P S,sites a m t P T] at dis
  exact Set.disjoint_left.mp dis (Set.mem_iUnion₂.mpr ⟨e,he,hv⟩)
    (Set.mem_iUnion₂.mpr ⟨e,ht,hv⟩)

theorem constant : Constant := constant_of_belt belt

theorem annulus_of_slice (cut : Slice) : Annulus := by
  intro a m t P c u S T big deep gap
  obtain ⟨dis,sep⟩ := gap_disjoint gap
  refine ⟨primal a m t P S T dis,(dualSplit _ S T sep).mpr ?_⟩
  rw [dual_dual]
  intro y hy zero
  rw [← (grounded a m t P).1] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨b,hb⟩ := constant a m t P c u S T big deep gap x zero
  exact cut a m t P c u S T big deep gap x hx zero b hb
    (admissible a m t P c u S T big deep gap x hx zero b hb)

end GroupOptimization.GeneralDeltaIP.WallRegion
