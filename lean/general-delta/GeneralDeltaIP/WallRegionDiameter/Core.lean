import GeneralDeltaChallenges.WallRegionDiameter
import GeneralDeltaIP.WallRegionAnnulus.Core
import GeneralDeltaIP.WallRegionSites.Results

/-! # An annular gap cannot separate a connected piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem Panel.deep.mono {c : Site P.r} {d k : ℕ}
    (deep : P.deep c d) (le : k ≤ d) : P.deep c k := by
  constructor
  · have := deep.1
    unfold depth at this ⊢
    omega
  exact fun v hv ↦ deep.2 v (by unfold far within close at hv ⊢; omega)

theorem enclosed_of_annulus (sep : Annulus) (holes : Hole) (parts : Partition) :
    Enclosed := by
  intro a m t P c L z i deep pol clean small hc
  obtain ⟨u,big,le,miss⟩ := holes P.r c (start a m) _ _ small
  change 8*u ≤ reach a m at le
  unfold start at big
  obtain ⟨S,T,eq,gap⟩ := parts a m t P c u _ (by omega) miss
  have live : S.Nonempty := by
    rw [← eq,sites a m t P _] at hc
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hc
    rcases he with h|h
    · exact ⟨e,h⟩
    have inc : c ∈ P.sites T := by
      rw [sites a m t P _]
      exact Set.mem_iUnion₂.mpr ⟨e,h,loc⟩
    exact (gap.2 c inc (by unfold far within close; omega)).elim
  have dis := (gap_disjoint gap).2
  obtain ⟨pri,du⟩ := sep a m t P c u S T big (deep.mono le) gap
  have split : Splits L S T := by
    rcases pol with rfl|rfl
    · simpa only [dual_dual] using (dualSplit (dual P.R) S T dis).mp du
    exact (dualSplit P.R S T dis).mp pri
  rw [← uncut L z clean i S T eq split live]
  intro v hv
  have near := gap.1 v hv
  unfold far within close at near ⊢
  omega

theorem diameter_of_enclosed (enc : Enclosed) : Diameter := by
  intro a m t P M _ L z s f model i c hc deep
  obtain ⟨order,small⟩ := model.small i
  refine enc a m t P c L z i deep model.polarity model.clean
    (bounded a m t P _ ?_ small) hc
  rcases model.polarity with rfl|rfl
  · exact order
  rwa [cutOrder_dual] at order

end GroupOptimization.GeneralDeltaIP.WallRegion
