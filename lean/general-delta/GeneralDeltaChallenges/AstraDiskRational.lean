import GeneralDeltaChallenges.AstraDiskSparse

/-! # D.7. Rational minors, clique exclusion and signed ratios -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Paper.S3.Sparse Binary Cap Saturation Replication Module
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I]
  {D p : ℕ} {L : Code ℚ E}


/-- Matched projections and sections in any number and order. -/
def RationalBounds : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (L : Code ℚ E) (D : ℕ),
    rho L ≤ D → ∀ (M : Code ℚ I) (V : Code (ZMod 2) I), PairedMinor L M V →
      rho M ≤ D ∧ distance (modTwo M) V ≤ Nat.log 2 D

def RationalExclusion : Prop :=
  ∀ {E : Type} [Fintype E] (L : Code ℚ E) (D p : ℕ),
    rho L ≤ D → ¬ HasMinor (modTwo L) (Clique.gradient p) →
    ¬ sMinor L (full ℚ (p + 8 * Nat.log 2 D))

/-- A single palette, including zero, valid simultaneously on all lines. -/
def RationalRatios : Prop :=
  ∀ {E : Type} [Fintype E] (L : Code ℚ E) (D : ℕ), rho L ≤ D →
    ∃ C : Finset ℚ, C.card ≤ 2 * D^2 + 1 ∧
      ∀ {I : Type} [Fintype I] (M : Code ℚ I), HasMinor L M → finrank ℚ M = 1 →
        ∀ x ∈ M, ∀ i j, x j ≠ 0 → x i / x j ∈ C ∧ -(x i / x j) ∈ C

def RationalMinors : Prop := RationalBounds ∧ RationalExclusion ∧ RationalRatios

end GroupOptimization.GeneralDeltaIP.Astra.Disk
