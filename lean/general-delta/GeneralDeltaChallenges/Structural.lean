import GeneralDeltaChallenges.Minors
import GeneralDeltaChallenges.Triangular
import GeneralDeltaChallenges.Flags

/-! # Auditable structural statements

These are smaller than the research records. Each proposition specifies
the exact part that can be used without the rest of the argument.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation Cap Module

/-- Rational duality preserves every normalized magnitude. Reduction by
saturation preserves dimension and commutes with orthogonal complementation. -/
def Duality : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
    spectrum (dual L) = spectrum L ∧ finrank (ZMod 2) (modTwo L) = finrank ℚ L ∧
      modTwo (dual L) = dual (modTwo L)

/-- Project on the complement of S and section on S. In addition to the
parity conclusion of e001c5d5dcba9a11, the multiplier is divisible by two
to the full projected rank loss. -/
def CutDescent : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
    [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
    let t := finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)
    project (modTwo L) Sᶜ ≤ modTwo (project L Sᶜ) ∧
      modTwo (sectionSpace L S) ≤ sectionSpace (modTwo L) S ∧
      t ≤ Nat.log 2 (rho L) ∧
      (∃ m : ℕ, 0 < m ∧ 2^t ∣ m ∧
        ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S),
          m * x * y ∈ spectrum L) ∧
      2^t * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L

/-- Any sequence of corresponding rational and binary coordinate minors. -/
def MinorComparison : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ))
    (M : Submodule ℚ (κ → ℚ)) (N : Submodule (ZMod 2) (κ → ZMod 2)),
    PairedMinor L M N →
      2 ^ distance (modTwo M) N * rho M ≤ rho L ∧
      d₂ M + Nat.log 2 (rho M) ≤ d₂ L + Nat.log 2 (rho L)

/-- The binary images of spaces of normalized cap one. -/
def RegularLifts : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    Regular U ↔ ∃ L : Submodule ℚ (ι → ℚ), AtMost L 1 ∧ modTwo L = U

/-- The binary specialization of the triangular bound under a normalized cap. -/
def TriangularBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ℕ) (L : Submodule ℚ (ι → ℚ)),
    AtMost L D → Triangular.tau (modTwo L) ≤ Nat.log 2 D

/-- Triangular length detects regularity and cannot increase under minors. -/
def TriangularMinors : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)),
    Minor U V → Triangular.tau V ≤ Triangular.tau U ∧
      Triangular.tau (dual V) = Triangular.tau V ∧ (Triangular.tau V = 0 ↔ Regular V)

/-- The flag bound from 2adcffdd0703a29d(2). -/
def FlagBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
    Flag.nonregularity U ≤ 2 ^ (Triangular.tau U + 1) - 2

end GroupOptimization.GeneralDeltaIP
