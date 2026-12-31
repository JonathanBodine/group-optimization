import GeneralDeltaIP.TerminalInduction.Basic
import GeneralDeltaIP.TerminalLift.Weak

/-! # Induction on rank, then on the number of nonpublic columns -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations

private theorem off_public (large : LargeSide) (small : SmallSides)
    {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (pub : Public Q t) (tr : Traces S Q t)
    (strong : Strong S Q) (off : Disjoint S (Q : Set K))
    (rank : 5 ≤ rk (whole S Q)) (draw : DrawThrough (rk (whole S Q) - 1)) :
    Drawing S Q t := by
  induction S using WellFounded.induction (measure (fun S : Set K ↦ S.ncard)).wf with
  | h S ih =>
    by_cases short : Short S Q
    · by_cases stuck : Stuck S Q
      · exact small S Q t pub tr strong off rank draw short stuck
      unfold Stuck at stuck
      push Not at stuck
      obtain ⟨x, hx, smaller⟩ := stuck
      have same := deleteRank S Q x strong hx
      apply oneLess S Q t x pub tr strong hx smaller
      have less : (S \ {x}).ncard < S.ncard :=
        Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h ↦ (h hx).2 rfl⟩
      exact ih _ less (tr.mono Set.sdiff_subset) smaller (off.mono_left Set.sdiff_subset)
        (by rwa [same]) (by rwa [same])
    exact large S Q t pub tr strong off rank draw short

private theorem through_rank (large : LargeSide) (small : SmallSides) (n : ℕ) :
    DrawThrough n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ M _ S Q t bound pub tr strong
    by_cases low : rk (whole S Q) ≤ rk Q + 1
    · exact nearBase S Q t pub tr strong low
    have lower := pub.lower
    have high : 5 ≤ rk (whole S Q) := by omega
    obtain ⟨st, same, restore⟩ := strip S Q t strong
    apply restore pub tr
    apply off_public large small (outside S Q) Q t pub (tr.mono Set.sdiff_subset) st
      (Set.disjoint_left.mpr fun _ hx hq ↦ hx.2 hq)
    · rwa [same]
    rw [same]
    exact ih _ (by omega)

theorem induction : Induction := by
  intro large small K _ _ _ M _ S Q t
  exact through_rank large small (rk (whole S Q)) S Q t le_rfl

end GroupOptimization.GeneralDeltaIP.Terminal
