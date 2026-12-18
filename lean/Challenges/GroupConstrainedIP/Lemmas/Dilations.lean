import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.LinearData
import Challenges.GroupConstrainedIP.MatrixPromises

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Section 14.1 and (14.1). For a vertex v and dilation t, r lists the tight rows R,
I selects a tight basis, and h is the least positive denominator of v. -/
structure Cone (p n k : ℕ) where
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Fractions n
  v : Fractions n
  t : ℤ
  r : Fin k → Fin p
  I : Fin n → Fin p
  h : ℕ

namespace Cone

variable {p n k : ℕ} (X : Cone p n k)

/-- Section 14.1. The tight basis B consists of the rows indexed by I. -/
def B := X.A.submatrix X.I id

/-- Hypotheses before (14.1), with h the least denominator. -/
def Standing :=
  RankMinors X.A 3 ∧ 2 ≤ X.t ∧ X.B.det ≠ 0 ∧
  Vertex X.A (intVec ℚ X.b) X.v.val ∧
  (∀ y, overQ X.A *ᵥ y ≤ intVec ℚ X.b → X.c.val ⬝ᵥ X.v.val ≤ X.c.val ⬝ᵥ y) ∧
  Function.Injective X.r ∧
  (∀ i, i ∈ Set.range X.r ↔ (overQ X.A *ᵥ X.v.val) i = X.b i) ∧
  (∀ j, X.I j ∈ Set.range X.r) ∧ (¬∃ z, X.t • X.v.val = intVec ℚ z) ∧
  IsLeast {d : ℕ | 0 < d ∧ ∃ z, d • X.v.val = intVec ℚ z} X.h

/-- Section 14.1 and (14.1). Normalize the tight rows by B⁻¹ to obtain D. -/
def Represents (D : Mat ℤ k n) := overQ D = overQ (X.A.submatrix X.r id) * (overQ X.B)⁻¹

/-- Equation (14.1). Membership in the prescribed residue class uses the image lattice. -/
def Allowed (D : Mat ℤ k n) (z : Vec ℤ n) :=
  0 ≤ D *ᵥ z ∧ ∃ y, X.t • (X.b ∘ X.I) - z = X.B *ᵥ y

/-- Equation (14.1). The cost after subtracting the constant at tv. -/
def cost (z : Vec ℤ n) := -(X.c.val ⬝ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ z))

/-- Claim 14.A. Only circuits with nonzero class are used. -/
def ShortOptimum (D : Mat ℤ k n) (z : Vec ℤ n) :=
  X.Allowed D z ∧ (∀ y, X.Allowed D y → X.cost z ≤ X.cost y) ∧
  ∃ l ≤ X.h - 1, ∃ f : Fin l → Vec ℤ n, (∑ i, D *ᵥ f i) = D *ᵥ z ∧
    ∀ i, Circuit (Circuits.columns D) (D *ᵥ f i) ∧ ConformalTo (D *ᵥ f i) (D *ᵥ z) ∧
      ¬∃ y, f i = X.B *ᵥ y

/-- Claim 14.A. Supply the dilation, original data, vertex, tight rows and selected basis. -/
def input : Value :=
  .pair (.rat X.t) (.pair (.integerMatrix X.A) (.pair (.integerVector X.b)
    (.pair (.fractions X.c) (.pair (.fractions X.v)
      (.pair (.vec k fun i ↦ .idx (X.r i).val) (.vec n fun j ↦ .idx (X.I j).val))))))

end Cone

/-- Claim 14.A (Number of circuits). In the fractional case of Theorem 1.8, return an optimum
z of (14.1) in strongly polynomial time or certify infeasibility. Its image Dz must be a
conformal sum of at most h − 1 circuits of nonzero class. Only z is returned on success. -/
theorem numberOfCircuits :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n k : ℕ) (X : Cone p n k) D,
      X.Standing → X.Represents D → Runs q d e (p+n) X.input fun out ↦
        (out = noResult ∧ ¬∃ z, X.Allowed D z) ∨
        ∃ z, out = withResult (.integerVector z) ∧ X.ShortOptimum D z := by
  sorry

/-- Claim 14.B (Feasibility after decoding). Under the same vertex and basis hypotheses
in Theorem 1.8, every optimum of the form in Claim 14.A decodes to a point of tP. -/
theorem feasibilityAfterDecoding :
    ∀ (p n k : ℕ) (X : Cone p n k) D z, X.Standing → X.Represents D → X.ShortOptimum D z →
      ∃ x, intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z ∧ X.A *ᵥ x ≤ X.t • X.b := by
  sorry

end GroupOptimization.GroupConstrainedIP
