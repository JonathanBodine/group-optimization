import GeneralDeltaIP.WallRegionCount.Results
import GeneralDeltaIP.WallRegionNet.Results

/-! # A uniform site bound for small shores of order at most two -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

theorem net : Net := net_of_few few

theorem bounded : Bounded := by
  intro a m t P S order small
  obtain ⟨A,ha,cov⟩ := net a m t P S
  apply (count a P.r A _ cov).trans
  unfold siteLimit
  apply Nat.mul_le_mul_right
  change (P.groups S).ncard ≤ Brick.allowance 10 at small
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
