import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.MinorSets
import Challenges.GroupConstrainedIP.Lemmas.RegularData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n : ℕ}

/-- Claims I.A and I.B. The entries of a ternary row or vector lie in {−1, 0, 1}. -/
def Ternary {ι : Type} (v : ι → ℤ) := ∀ i, |v i| ≤ 1

/-- Claim I.A (Recovering the two TU matrices). In the numerical case of Theorem 15.5,
assume a ≥ 3, the minor promise and the entrywise ternary decomposition. Both matrices
are TU and their difference has rank at most one. The smallest-violation argument
used again in Claim I.B applies to any ternary matrix, independently of a and A. -/
theorem recoveringTwoTUMatrices :
    (∀ (a : ℤ) (A T T' : Mat ℤ p n), 3 ≤ a →
      (∀ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), InMinorSet a (A.submatrix I J).det) →
      (∀ i, Ternary (T i) ∧ Ternary (T' i)) → A = (a+1) • T - a • T' →
        TotallyUnimodular T ∧ TotallyUnimodular T' ∧ (overQ (T-T')).rank ≤ 1) ∧
    (∀ T : Mat ℤ p n, (∀ i, Ternary (T i)) → ¬TotallyUnimodular T →
      ∃ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), |(T.submatrix I J).det| = 2) := by
  sorry

/-- Claims I.B and I.C. The proof of Theorem 15.6 observes two distinct nonunit
magnitudes by one row exchange. Choose a whenever it occurs in this pair.
Choose 2a + 1 only for the pair a + 1, 2a + 1. -/
def PreferredBasis (A : Mat ℤ p n) (r : Fin n → Fin p) (a : ℤ) :=
  let d := |(A.submatrix r id).det|
  ∃ i j, let other := |(A.submatrix (Function.update r i j) id).det|
         (d = a ∧ (other = a+1 ∨ other = 2*a+1)) ∨
         (d = 2*a+1 ∧ other = a+1)

namespace MinorBasis

/-- Claims I.B and I.C. The intermediate magnitude ζ between a and 2a+1. -/
def ζ (a : ℤ) := a+1

/-- Claims I.B and I.C. The preferred determinant magnitude is a for ν = 1 and
2a+1 for ν = 2. -/
def d (a ν : ℤ) := ν * ζ a - 1

/-- Claims I.B and I.C. Normalize A on the selected row basis B. -/
def M (A : Mat ℤ p n) (r : Fin n → Fin p) := Regular.normalize (overQ A) r

end MinorBasis

/-- Claims I.B and I.C. The basis magnitudes are a and one of a+1 or 2a+1,
or else 2a+1 and a+1. After selecting the first, d = ν(a+1) − 1 and M = AB⁻¹.
No single exchange now gives a unit basis. -/
def ChosenBasis (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) :=
  let d := MinorBasis.d a ν
  3 ≤ a ∧ (ν = 1 ∨ ν = 2) ∧ Primitive A ∧
  (∀ I : Fin n → Fin p, InMinorSet a (A.submatrix I id).det) ∧
  PreferredBasis A r a ∧ |(A.submatrix r id).det| = d ∧
  ∀ i j, |(d : ℚ) * MinorBasis.M A r i j| ≠ 1

/-- Claim I.B. With the preferred basis and no unit exchange, T is the TU part
of M and u,v are the nonzero ternary factors of its rank-one correction.
Adjoining the row vᵀ to T gives the minor bound for Theorem 15.6. -/
def FractionalPart (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ)
    (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) :=
  TotallyUnimodular T ∧ u ≠ 0 ∧ v ≠ 0 ∧ Ternary u ∧ Ternary v ∧
    MinorBasis.M A r =
      overQ T + ((MinorBasis.ζ a : ℚ) / MinorBasis.d a ν) • overQ (vecMulVec u v) ∧
    AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) 2

/-- Claim I.B, equation (I.2). Each square minor of T + λuvᵀ has integral affine
coefficients satisfying both unit bounds used in Proposition 15.8. -/
def TwoUnitMinors (T : Mat ℤ p n) (u : Vec ℤ p) (v : Vec ℤ n) (ν : ℤ) :=
  ∀ (k : ℕ) (I : Fin k → Fin p) (J : Fin k → Fin n), ∃ σ ξ : ℤ,
    (∀ t : ℤ, ((T + t • vecMulVec u v).submatrix I J).det = σ + t * ξ) ∧
    |σ| ≤ 1 ∧ |ξ + (ν-1)*σ| ≤ 1

/-- Claim I.B. Supply A, the ordered row indices of B and the integers a and ν.
The potentially large value a occupies a rational register. -/
def selectedBasisInput (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) : Value :=
  .pair (.integerMatrix A) (.pair (.vec n fun i ↦ .idx (r i).val) (.pair (.rat a) (.rat ν)))

/-- Claim I.B (Rank-one fractional part). From the basis selected in the proof of
Theorem 15.6, construct T TU and u,v nonzero ternary with AB⁻¹ = T + ((a+1)/d)uvᵀ
and every square minor of T with vᵀ adjoined bounded by two in magnitude.
The same decomposition satisfies (I.2) for recognition.
Operations are polynomial in p+n and register sizes polynomial in p+n and input width. -/
theorem rankOneFractionalPart :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ),
      ChosenBasis A r a ν →
      Runs q d e (p+n) (selectedBasisInput A r a ν) fun out ↦
        ∃ T u v, out = .pair (.integerMatrix T) (.pair (.integerVector u) (.integerVector v)) ∧
          FractionalPart A r a ν T u v ∧ TwoUnitMinors T u v ν := by
  sorry

/-- Claim I.C (An integral change of variables). Under the standing basis and decomposition
of Claim I.B, the change of variables is a bijection onto vᵀz = dt. Its inverse
extends to the ambient lattice by correcting z along w = vⱼeⱼ for any unit entry vⱼ.
The equation for B times the extension specifies B⁻¹(z − w(vᵀz − dt)) on all inputs. -/
theorem integralChangeOfVariables :
    ∀ (A : Mat ℤ p n) (r : Fin n → Fin p) (a ν : ℤ) T u v,
      ChosenBasis A r a ν → FractionalPart A r a ν T u v →
      let B := A.submatrix r id
      let d := MinorBasis.d a ν
      -- BijOn requires every image to satisfy vᵀz = dt, so the division is exact.
      let f := fun x ↦ (B *ᵥ x, (v ⬝ᵥ (B *ᵥ x)) / d)
      Set.BijOn f Set.univ {zt | v ⬝ᵥ zt.1 = d * zt.2} ∧
      (∃ j, |v j| = 1) ∧
      ∀ j, |v j| = 1 → ∃ g : (Vec ℤ n × ℤ) →ₗ[ℤ] Vec ℤ n,
        Function.LeftInverse g f ∧
        ∀ z t, B *ᵥ g (z,t) = z - (v ⬝ᵥ z - d*t) • Pi.single j (v j) := by
  sorry

end GroupOptimization.GroupConstrainedIP
