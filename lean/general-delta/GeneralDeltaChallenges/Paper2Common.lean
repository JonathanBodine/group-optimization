import GeneralDeltaChallenges.Paper2Prime
import GeneralDeltaChallenges.Paper2ShortFlag
import GeneralDeltaChallenges.Lattice
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Data.Nat.Choose.Basic

/-! # The common lattice quotient of Theorem 2.6 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)}

/-- The denominator of the quotient, regarded inside the saturated sum lattice. -/
def relations (L R : Submodule ℚ (ι → ℚ)) : Submodule ℤ (integralPoints (L ⊔ R)) :=
  (integralPoints L ⊔ integralPoints R).comap (integralPoints (L ⊔ R)).subtype

abbrev G (L R : Submodule ℚ (ι → ℚ)) := (integralPoints (L ⊔ R)) ⧸ relations L R

def index (L R : Submodule ℚ (ι → ℚ)) := Nat.card (G L R)

def rank (L R : Submodule ℚ (ι → ℚ)) (p : ℕ) [Fact p.Prime] :=
  finrank (ZMod p) (ModN (G L R) p)

def gap (L R : Submodule ℚ (ι → ℚ)) := finrank ℚ L - finrank ℚ ↥(L ⊓ R)

def Magnitudes : Prop :=
  ∀ {ι : Type} [Fintype ι] (L R : Submodule ℚ (ι → ℚ)),
    Finite (G L R) ∧ index L R * max (rho (L ⊓ R)) (rho (L ⊔ R)) ≤
      (gap L R + gap R L).choose (gap L R) * rho L * rho R

def Codimensions : Prop :=
  ∀ {ι : Type} [Fintype ι] (L R : Submodule ℚ (ι → ℚ)) (p : ℕ) [Fact p.Prime],
    modP p (L ⊓ R) ≤ modP p L ⊓ modP p R ∧
    modP p L ⊔ modP p R ≤ modP p (L ⊔ R) ∧
    finrank (ZMod p) (modP p (L ⊓ R)) + rank L R p =
      finrank (ZMod p) ↥(modP p L ⊓ modP p R) ∧
    finrank (ZMod p) ↥(modP p L ⊔ modP p R) + rank L R p =
      finrank (ZMod p) (modP p (L ⊔ R))

def vanishing (X : Set ι) := LinearMap.ker (restrictCoords ℚ X)

def Coordinate : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (X : Set ι)
    [Fintype X] [Fintype ↥(Xᶜ : Set ι)],
    let R := vanishing X
    index L R * rho (project L X) * rho (sectionSpace L Xᶜ) ≤ rho L ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      let d := finrank ℚ (project L X) - finrank (ZMod p) (project (modP p L) X)
      p ^ d ∣ index L R ∧ d = rank L R p ∧ d ≤ Nat.log p (rho L)

open GroupSFM GroupSFM.Machine

def upper (D k : ℕ) := (2*k).choose k * D * D

variable {a b n h j : ℕ}

/-- The table also encodes a homomorphism from the actual lattice by applying W. -/
def Table (L R : Submodule ℚ (Fin n → ℚ)) (W : Matrix (Fin b) (Fin n) ℤ)
    (T : Labelling.{0} b) : Prop :=
  T.m = index L R ∧ ∃ f : G L R ≃+ T.G, ∀ y : integralPoints (L ⊔ R),
    f ((relations L R).mkQ y) = IP.evaluate T.γ (W *ᵥ y.val)

def correct (D k : ℕ) (H : Matrix (Fin h) (Fin n) ℤ) (K : Matrix (Fin j) (Fin n) ℤ)
    (out : Value) : Prop :=
  let L := Cap.rowSpace H
  let R := Cap.rowSpace K
  ∃ (F : Matrix (Fin (gap L R)) (Fin n) ℤ)
    (W : Matrix (Fin (gap R L)) (Fin n) ℤ) (T : Labelling.{0} (gap R L)),
    out = .pair (.pair (.integerMatrix F) (.integerMatrix W)) (.pair (.idx T.m) T.input) ∧
    Table L R W T ∧
    ShortFlag.Equations R (L ⊔ R) F ∧ ShortFlag.Equations L (L ⊔ R) W ∧
    ShortFlag.small F (upper D k - 1 + k * D) ∧ ShortFlag.small W (upper D k - 1 + k * D)

def Program : Prop :=
  ∀ D k : ℕ, 1 ≤ D → ∃ (q : ICode) (d e : ℕ),
    ∀ {h j n : ℕ} (H : Matrix (Fin h) (Fin n) ℤ) (K : Matrix (Fin j) (Fin n) ℤ),
      let L := Cap.rowSpace H
      let R := Cap.rowSpace K
      LinearIndependent ℚ (overQ H).row → LinearIndependent ℚ (overQ K).row →
      rho L ≤ D → rho R ≤ D → gap L R ≤ k → gap R L ≤ k →
      Runs q d e (h+j+n) (ShortFlag.input H K) (correct D k H K)

def CommonLatticeQuotient : Prop := Magnitudes ∧ Codimensions ∧ Coordinate ∧ Program

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
