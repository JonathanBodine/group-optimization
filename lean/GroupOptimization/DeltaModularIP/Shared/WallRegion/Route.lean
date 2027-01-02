import GroupOptimization.DeltaModularIP.Shared.Brick.Supply
import GroupOptimization.DeltaModularIP.Shared.WallRegion.Slice

/-! # A quantified selection problem on the marked graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Brick Compass

theorem first :
    open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter in
    open Patchwork Fringe in
    open DeviceClique in
    ∀ Q : Geometry, Search (@Q) → Draw (@Q) := by
  intro Q search d p g settings a b c _ _ hc need
  obtain ⟨n,produceGraph⟩ := produce p (b+1) (by have := settings.2.1; omega)
  let u := Brick.size g (b+1)
  choose budget enough using fun m ↦ search a m u n
  let h := fun m ↦ max (b+1) (budget m)
  choose minimum pick using fun m ↦ enough m (need (h m))
  let scale := fun m ↦ minimum m + a + 20 + Brick.height 10 + allowance 10 + u
  let H := (Finset.range (Level scale + 1)).sup h
  refine ⟨H,c * required scale,?_⟩
  intro r hr I _ L test given
  obtain ⟨m,choice,P,i,covered⟩ := build L r a b c scale hc
    (fun m ↦ by unfold scale; omega) hr given
  have small : h m ≤ H := Finset.le_sup (f := h) (mem_range.mpr (by omega))
  have high : Brick.height 10 ≤ 12*scale m := by unfold scale; omega
  have wide : allowance 10 + u < (12*scale m - 1)*(12*scale m - 1) := by
    have lt : allowance 10 + u < 12*scale m - 1 := by unfold scale; omega
    exact lt.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨inj,words⟩ := exactSteps a m (scale m) P
  obtain ⟨M,mi,W,z,s,f,model,lack,sizes',widths⟩ :=
    produceGraph _ P.R i P.B _ P.lengths P.steps g covered test.2.2 settings.2.2.1
      test.2.1 high wide P.regular inj words
  obtain ⟨X,free',drawn⟩ := pick m (scale m) (by unfold scale; omega) P
    W z s f model lack sizes' widths
  exact ⟨h m,small,takeRegion Q _ P.R W i P.B _ _ _ _ _ _ z s f covered model X free' drawn⟩

end GroupOptimization.DeltaModularIP.Shared.WallRegion

end
