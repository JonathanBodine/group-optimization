import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

theorem uncrossedAfterCuts {R C S T : Type} (B : ChartData R C S T)
    {K : ℕ → Type} {N n : ℕ} (L : ∀ j, Strands B.A (K j) N) (stages : CuttingStages n L)
    (j : ℕ) (pos : 1 ≤ j) (le : j ≤ n) : Uncrossed (L j) := by
  induction j, pos using Nat.le_induction with
  | base => exact stages.1
  | succ d hd ih =>
    obtain ⟨H, g, _, _, part, row, gap, same⟩ := stages.2 d hd le
    obtain ⟨_, tight, compatible⟩ := Shared.Track.retain
      (asPlan B (L d)) (asPlan B (L (d + 1))) g H ⟨part, fun i ↦ congrFun row i, gap, same⟩
    have old := ih (by omega)
    exact ⟨tight old.1, compatible old.2⟩

end GroupOptimization.DeltaModularIP
end
