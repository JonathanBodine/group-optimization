import GeneralDeltaChallenges.WordParts

/-! # Small lifts under an absolute full-minor bound

The right side is integral. No assumption about total unimodularity is
needed to control denominators, restrict an integral preimage to the
support or delete a bounded set of coordinates.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

def realMatrix (A : Matrix J (Fin N) ℤ) : Matrix J (Fin N) ℝ :=
  A.map (Int.castRingHom ℝ)

structure MaxMinors (A : Matrix J (Fin N) ℤ) (d : ℕ) : Prop where
  pivot : ∃ I, (A.submatrix id I).det ≠ 0
  bound : ∀ I, (A.submatrix id I).det.natAbs ≤ d

def On (F : Finset (Fin N)) {K : Type} [Zero K] (x : Fin N → K) : Prop :=
  ∀ i, i ∉ F → x i = 0

/-- After clearing denominators, a preimage can be chosen on the original
support, even if the columns that remain do not have full rank. -/
def BasicLift : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    (A : Matrix J (Fin N) ℤ), MaxMinors A d →
    ∀ (F : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
      On F x → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
      ∃ y : Fin N → ℤ, On F y ∧ A *ᵥ y = (d.factorial : ℤ) • b

/-- In the unit box with an integral right side, one
can choose a point with denominators dividing d!, without increasing
the sum on prescribed coordinates. -/
def BasicBox : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    (A : Matrix J (Fin N) ℤ), MaxMinors A d →
    ∀ (F S : Finset (Fin N)) (x : Fin N → ℝ) (b : J → ℤ),
      On F x → (∀ i, 0 ≤ x i ∧ x i ≤ 1) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
      ∃ y : Fin N → ℝ, On F y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
        realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧ (∑ i ∈ S, y i) ≤ (∑ i ∈ S, x i) ∧
        ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t

/-- Delete a bounded set while preserving the exact right hand side. -/
def SmallDeletion : Prop :=
  ∀ d c : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}
      (A : Matrix J (Fin N) ℤ), MaxMinors A d →
      ∀ (F S : Finset (Fin N)), S.card ≤ c → ∀ (x : Fin N → ℝ) (b : J → ℤ),
        On F x → (∀ i, 0 ≤ x i ∧ x i ≤ δ) → realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)) →
        ∃ y : Fin N → ℝ, On (F \ S) y ∧ (∀ i, 0 ≤ y i ∧ y i ≤ ε) ∧
          realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ))

end GroupOptimization.GeneralDeltaIP.Gain
