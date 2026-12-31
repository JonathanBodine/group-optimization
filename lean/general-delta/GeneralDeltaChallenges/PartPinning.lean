import GeneralDeltaChallenges.Frame

/-!
# Pinning bounded unions to a family with small lifts

The input family is indexed by rational equation spaces. Membership
of the remaining equations is required after the specified pins. The
target family may depend on the number of selected parts.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

def TUFamily : Family := fun _ X ↦ Cap.rho X ≤ 1

def Pinned (P Q : Family) (c : ℕ) : Prop :=
  ∃ k : ℕ, ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ z, (∀ i, z i = 0 ∨ z i = 1) → ∀ f : Fin m → Fin N → ℤ, Maximum T z f →
    ∀ A : Finset (Fin m), A.card ≤ c → ∃ S : Finset (Fin N), S.card ≤ k ∧
      ∀ σ : Fin N → ℤ, (∀ i, |σ i| = 1) →
        Fits Q (restrictCols (unionSupport f A \ S) (signedCols T σ))

def PinnedReduction : Prop :=
  ∀ (P : Family) (a d : ℕ), CopyClosed P →
    (∀ c : ℕ, ∃ Q : Family, Pinned P Q c ∧ ClassLift Q a d) → ClassSplitting P a d

def RegularLift : Prop :=
  ∀ a d : ℕ, 0 < d → ClassLift TUFamily a d

def PinnedSplitting : Prop :=
  ∀ (P : Family), CopyClosed P → (∀ c, Pinned P TUFamily c) →
    ∀ a d, 0 < d → ClassSplitting P a d

end GroupOptimization.GeneralDeltaIP.Gain
