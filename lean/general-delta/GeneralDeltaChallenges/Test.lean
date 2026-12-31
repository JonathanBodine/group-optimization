import GeneralDeltaChallenges.Minors

/-! # The depth and minor tests in 8714688ae8ac4533

Each recursive call starts with a rational space and takes its own saturated
reduction. In particular the two children need not be obtained by taking
the same operations on the parent's binary space.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap Saturation

/-- Internal four-connectivity in either field, including the size condition. -/
def InternalFour {K ι : Type} [Field K] [Fintype ι] (L : Submodule K (ι → K)) : Prop :=
  4 ≤ Fintype.card ι ∧ ∀ S : Set ι,
    min 2 (min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι))) ≤ cutOrder L S ∧
    (4 ≤ Nat.card S → 4 ≤ Nat.card ↥(Sᶜ : Set ι) → 3 ≤ cutOrder L S)

/-- A low order in either field triggers the requirement. -/
def LowCut (w : ℕ) {ι : Type} (L : Submodule ℚ (ι → ℚ)) (S : Set ι) : Prop :=
  cutOrder L S ≤ w ∨ cutOrder (modTwo L) S ≤ w

/-- Depth zero is vacuous. For each low cut choose one shore on which
both operations preserve the entire spectrum and pass the next test.
The opposite shore has cap one (a TU row basis) for both operations. -/
def Requirement (w : ℕ) : ℕ → {ι : Type} → [Fintype ι] → Submodule ℚ (ι → ℚ) → Prop
  | 0, _, _, _ => True
  | n + 1, ι, _, L => ∀ (S : Set ι) [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
      LowCut w L S → cutOrder L S = cutOrder (modTwo L) S ∧
        ((rho (project L Sᶜ) = 1 ∧ rho (sectionSpace L Sᶜ) = 1 ∧
          spectrum (project L S) = spectrum L ∧ spectrum (sectionSpace L S) = spectrum L ∧
          Requirement w n (project L S) ∧ Requirement w n (sectionSpace L S)) ∨
         (rho (project L S) = 1 ∧ rho (sectionSpace L S) = 1 ∧
          spectrum (project L Sᶜ) = spectrum L ∧ spectrum (sectionSpace L Sᶜ) = spectrum L ∧
          Requirement w n (project L Sᶜ) ∧ Requirement w n (sectionSpace L Sᶜ)))

/-- Test all rational coordinate minors, including the original space.
Connectivity and the depth requirement are evaluated on the minor itself. -/
def Tested (w a : ℕ) {ι : Type} (L : Submodule ℚ (ι → ℚ)) : Prop :=
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)), Minor L M →
    1 < rho M → InternalFour M → InternalFour (modTwo M) → Requirement w w M → d₂ M ≤ a

/-- The test is hereditary. The rational order of a low cut is controlled
even before testing it. At positive depth the requirement forces agreement,
which transfers internal four-connectivity for widths at least three. -/
def DepthTest : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (w : ℕ),
    (∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)) (a : ℕ),
      Tested w a L → Minor L M → Tested w a M) ∧
    (∀ (S : Set ι) (D : ℕ), LowCut w L S → rho L ≤ D → cutOrder L S ≤ w + 2 * Nat.log 2 D) ∧
    (∀ n : ℕ, Requirement w (n + 1) L →
      (∀ S : Set ι, LowCut w L S → cutOrder L S = cutOrder (modTwo L) S) ∧
      (3 ≤ w → InternalFour L → InternalFour (modTwo L)))

end GroupOptimization.GeneralDeltaIP
