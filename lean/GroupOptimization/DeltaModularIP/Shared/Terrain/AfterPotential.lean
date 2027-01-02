import GroupOptimization.DeltaModularIP.Shared.Terrain.PanelSites
import GroupOptimization.DeltaModularIP.Shared.Terrain.TreeLaws
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Assembly
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Comparison
import GroupOptimization.DeltaModularIP.Shared.Terminals.TerminalFind

/-! # From signed flow pricing to all parameter regimes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

theorem farmPricing : FarmPricing :=
  farmJoin farmExceptions farmTrials farmRound

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

theorem potentialPricing : PotentialPricing :=
  Terrain.Sorted.potentialReduction Terrain.Sorted.farmPricing

theorem afterPotential :
    FlowPricing → Pricing.BinarySolver ∧ Pricing.Remaining ∧ DistanceSolver ∧
      SolvableForAllBounds ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D) := by
  intro flow
  have price := factorCases flow potentialPricing
  have solve : Pricing.BinarySolver := by
    intro D g hd _ a
    apply Gain.centerPrice
    apply Gain.convertPricing _ _ D g (find D a)
    let t := level D a
    let q := qBound t
    let E := products (reported q) t
    let C := max D (2^(2^t*q))
    have enough : D ≤ C := le_max_left _ _
    have base : priced E := fun b hb m ↦
      priceProducts _ t b m hb (price q b hb m)
    have near := neighborhood E (readProducts _ t (readFrame q)) (Terrain.signedSplitting q t)
      base D C (total t t) g (by omega) enough
    apply Gain.Cut.weaken (F := around E C (total t t)) (C := D) _ near
    rintro n X z cap ⟨R,ok,dist,small,_⟩
    exact ⟨cap,R,ok,small.trans (le_max_right _ _),(distance_le_codimSum _ _).trans dist⟩
  exact ⟨solve,solve.remaining,Pricing.distanceSolver solve,afterComparison solve.remaining⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

end
