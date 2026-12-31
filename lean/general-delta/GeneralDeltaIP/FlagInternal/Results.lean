import GeneralDeltaChallenges.FlagInternal
import GeneralDeltaIP.FlagTangle.Results
import GeneralDeltaIP.FlagLaws.Results

/-! # Restoring a uniform bound from internally four-connected minors

Induct on the maximum number of nonregular layers. At the successor
step the induction hypothesis controls lower counts in every minor.
This supplies the orientation threshold for both restoration steps,
first on three-connected minors and then on the original space.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary

theorem InternalTest.minor {ι κ : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {a : ℕ}
    (test : InternalTest U a) (h : Minor U V) : InternalTest V a := by
  intro η _ W minor
  exact test W (h.trans minor)

private def bound (a L b : ℕ) := max (max (2 * a + L) (2 * L)) b

private theorem via_tangle {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {a L b : ℕ} (low : LowerCount U a)
    (restore : Tangle U L (Small U) → regularDistance U ≤ b) :
    regularDistance U ≤ bound a L b := by
  rcases le_or_gt (regularDistance U) (max (2 * a + L) (2 * L)) with le | gt
  · exact le.trans (le_max_left _ _)
  exact (restore (orientation U a L low gt)).trans (le_max_right _ _)

theorem restoration : Restoration := by
  intro one two k a
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro ι _ U count _
    exact ((vanishing U).mp (Nat.eq_zero_of_le_zero count)).zero.le
  | succ k ih =>
    obtain ⟨A,previous⟩ := ih
    have lower {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
        (count : nonregularity U ≤ k + 1) (test : InternalTest U a) : LowerCount U A := by
      intro κ _ V minor lt
      exact previous V (by omega) (test.minor minor)
    obtain ⟨L₂,b₂,_,restore₂⟩ := two (k+1) a
    obtain ⟨L₁,b₁,_,restore₁⟩ := one (k+1) (bound A L₂ b₂)
    refine ⟨bound A L₁ b₁,?_⟩
    intro ι _ U count test
    have three : ThreeTest U (bound A L₂ b₂) := by
      intro κ _ V minor connected
      have cv := (monotonicity U V minor).trans count
      have tv : InternalTest V a := test.minor minor
      exact via_tangle (lower V cv tv) fun t ↦
        restore₂ V (Small V) cv connected tv t (fun _ _ h ↦ h)
    exact via_tangle (lower U count test) fun t ↦
      restore₁ U (Small U) count three t (fun _ _ h ↦ h)

end GroupOptimization.GeneralDeltaIP.Flag
