import GeneralDeltaChallenges.TransferTables

/-! # Combining the three local bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

namespace Tables

variable {G I : Type} [AddCommGroup G] [Fintype I] {a J K p L b c : ℕ}
  {P : Tables I a G} {d : StarRefinement.Display a}

theorem Rule.weaken (h : P.Rule d J) (le : K ≤ J) : P.Rule d K := by
  intro z τ ker requests
  apply h z τ ker
  intro i
  obtain ⟨s,u,b,allow,hi,box,e,f⟩ := requests i
  exact ⟨s,u,b,allow,hi,fun j ↦ (box j).trans (Int.ofNat_le.mpr le),e,f⟩

theorem Estimate.weaken (h : P.Estimate d p L b) (le : b ≤ c) : P.Estimate d p L c := by
  intro H _ z τ w ker ok mark nn cap
  exact (h z τ w ker ok mark nn cap).trans (Nat.cast_le.mpr le)

end Tables

theorem threeCases : ThreeCases := by
  intro graphic cographic matrix q p hp
  obtain ⟨J, g⟩ := graphic q p hp
  obtain ⟨K, c⟩ := cographic q p hp
  obtain ⟨M, m⟩ := matrix q p hp
  refine ⟨max (max J K) M, fun L ↦ ?_⟩
  obtain ⟨x, gx⟩ := g L
  obtain ⟨y, cy⟩ := c L
  obtain ⟨z, mz⟩ := m L
  refine ⟨max (max x y) z, ?_⟩
  intro G _ _ card cop I _ a P d shape rule
  cases d with
  | graphic v D =>
    intro H _ z' τ w ker ok mark nn cap
    exact (gx card cop P D shape (rule.weaken (by omega)) z' τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))
  | cographic v D =>
    intro H _ z' τ w ker ok mark nn cap
    exact (cy card cop P D shape (rule.weaken (by omega)) z' τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))
  | matrix r A =>
    intro H _ z' τ w ker ok mark nn cap
    exact (mz card cop P A shape (rule.weaken (by omega)) z' τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))

end GroupOptimization.GeneralDeltaIP.Packing
