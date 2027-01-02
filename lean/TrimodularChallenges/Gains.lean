module

public import TrimodularChallenges.Mass

/-!
# Sections 9 and 10 · Charged packings and the two signs of a gain
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} [Fintype τ]

/-- Displacement of a finite list of rays with nonnegative real coefficients. -/
def displacement (r : τ → Fin n → ℤ) (w : τ → ℝ) :=
  ∑ i, w i • realVec (r i)

/-- The inequality is in the D coordinates, as required by Section 8. -/
structure Packing [Fintype ι] (D : Matrix ι (Fin n) ℤ) (z : Fin n → ℝ)
    (r : τ → Fin n → ℤ) (w : τ → ℝ) : Prop where
  nonneg : 0 ≤ w
  rays : ∀ i, 0 < w i → PositionRay D (r i)
  below : realMat D *ᵥ displacement r w ≤ realMat D *ᵥ z

/-- h = 3Fⱼ, for any choice of the designated loose row. -/
def gain (F : Matrix κ (Fin n) ℝ) (j : κ) (x : Fin n → ℝ) := 3 * (F *ᵥ x) j

/-- A common bound for packings of a single gain with the corresponding
weak sign on the whole support face. -/
def SignedGainBound (g : ℝ) : Prop :=
  ∃ B : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ), MassData D F γ L z →
    ∀ (j : κ) {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
      Packing D z r w → (∀ i, 0 < w i → gain F j (realVec (r i)) = g) →
      (∀ x, OnSupportFace D (displacement r w) x → 0 ≤ g * gain F j x) →
      ∑ i, w i ≤ B

/-- Theorem 9.1 (thm:negative). The support face can contain residue-two rays. -/
def NegativeGains : Prop := SignedGainBound (-2)

/-- Theorem 10.1 (thm:positive). -/
def PositiveGains : Prop := SignedGainBound 1

/-- All charged packings, including those with both signs or both residues. -/
def ChargedPackingBound : Prop :=
  ∃ B : ℝ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ)
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (z : Fin n → ℝ), MassData D F γ L z →
    ∀ {τ : Type} [Fintype τ] (r : τ → Fin n → ℤ) (w : τ → ℝ),
      Packing D z r w → (∀ i, 0 < w i → Charged γ (r i)) → ∑ i, w i ≤ B

/-- Lemma 9.2 (lem:onesign). The negative case is used inside its proof. -/
def ReductionToNonnegativeGains : Prop := PositiveGains → ChargedPackingBound

end GroupOptimization.TrimodularIP
