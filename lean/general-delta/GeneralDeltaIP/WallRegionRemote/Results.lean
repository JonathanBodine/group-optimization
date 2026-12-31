import GeneralDeltaChallenges.WallRegionBands
import GeneralDeltaIP.WallRegionJoins.Results
import GeneralDeltaIP.WallRegionCentral.Results

/-! # Independence of the marks on opposite sides of an annulus -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

theorem remote : Remote := by
  intro a m t P M _ L z s f c u X Y model mid big room left right
  have gap : P.gap c u (z ⁻¹' X) (z ⁻¹' Y) := ⟨left,right⟩
  have deep := (clearance a m t P c mid).1 c (by simp [far,within,close])
  obtain ⟨pri,du⟩ := annulus a m t P c u _ _ big (deep.mono room) gap
  have both : Apart L (z ⁻¹' X) (z ⁻¹' Y) ∧ Apart (dual L) (z ⁻¹' X) (z ⁻¹' Y) := by
    rcases model.polarity with rfl|rfl
    · exact ⟨pri,du⟩
    exact ⟨du,by rwa [dual_dual]⟩
  have dis := (gap_disjoint gap).2
  have bridge := reflect L z s f model.clean model.shows
  have sep : Disjoint (s ⁻¹' X) (s ⁻¹' Y) := by
    apply Set.disjoint_left.mpr
    intro j hx hy
    obtain ⟨e,eq⟩ := bridge.uses (Set.mem_range_self j)
    have first : z e ∈ X := eq.symm ▸ (show s j ∈ X from hx)
    have last : z e ∈ Y := eq.symm ▸ (show s j ∈ Y from hy)
    exact Set.disjoint_left.mp dis first last
  have zs : z ⁻¹' (X \ Y) = z ⁻¹' X := by
    exact Set.Subset.antisymm (fun _ h ↦ h.1)
      (fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩)
  have ss : s ⁻¹' (X \ Y) = s ⁻¹' X := by
    exact Set.Subset.antisymm (fun _ h ↦ h.1)
      (fun _ h ↦ ⟨h,Set.disjoint_left.mp sep h⟩)
  have misses : Disjoint (X \ Y) Y := Set.disjoint_left.mpr fun _ he hy ↦ he.2 hy
  have direct := bridge.forward _ _ misses
  have rev := bridge.backward _ _ misses
  rw [zs,ss] at direct rev
  have h := (dualSplit (dual (L.map f)) _ _ sep).mp (rev both.2)
  rw [dual_dual] at h
  exact ⟨direct both.1,h⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
