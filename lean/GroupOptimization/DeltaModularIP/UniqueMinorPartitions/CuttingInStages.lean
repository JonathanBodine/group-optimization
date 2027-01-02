import GroupOptimization.DeltaModularIP.Shared.Packet.Select
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.CuttingInStagesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.34, Claim 2 (Cutting in stages). In a finite bordered chart satisfying (∗),
start with uncrossed strands and make the simultaneous cuts of Claim 1 at stages 2 through n.
Every stage remains uncrossed. On the final strands every parallel family of length ℓ ≤ n
has fewer than 3ℓ + 2 members. -/
theorem cuttingInStages (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m)
    {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (B : ChartData R C S T) (_hB : BorderedChart h B) (_star : ShortJumps B n m)
    {K : ℕ → Type} [∀ j, Fintype (K j)] {N : ℕ} (L : ∀ j, Strands B.A (K j) N)
    (stages : CuttingStages n L) :
    (∀ j, 1 ≤ j → j ≤ n → Uncrossed (L j)) ∧ ShortReturns (L n) n := by
  refine ⟨uncrossedAfterCuts B L stages, ?_⟩
  have restrained (j : ℕ) (pos : 1 ≤ j) (le : j ≤ n) :
      Shared.Packet.restrained (asPlan B (L j)) j := by
    induction j, pos using Nat.le_induction with
    | base => exact firstStage B (L 1)
    | succ d hd ih =>
      obtain ⟨H, g, _, hits, part, row, gap, same⟩ := stages.2 d hd le
      apply Shared.Packet.advance (asPlan B (L d)) (asPlan B (L (d + 1))) g H
        ⟨part, fun i ↦ congrFun row i, gap, same⟩ (ih (by omega))
      intro τ simple t c b fam many
      exact hits τ ⟨hd, simple⟩ c (ofFamily B (L d) τ c b fam) many
  intro d t τ c short itinerary par
  obtain ⟨b, fam⟩ := parallelFamily B (L n) τ c par
  exact restrained n (by omega) le_rfl short τ c b itinerary.2 fam

end GroupOptimization.DeltaModularIP
end
