module

public import TrimodularChallenges.Mass

/-!
# Lemma 3.2(d) · Primitive rays and position coordinates

A primitive integral generator has content one in the original space.
Extremality is stated using arbitrary real decompositions in the cone.
-/
@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset

variable {ι : Type} {n : ℕ}

def HasIdentityRows (D : Matrix ι (Fin n) ℤ) : Prop :=
  ∀ j, ∃ i, ∀ y, (realMat D *ᵥ y) i = y j

def PrimitiveExtremeRay (D : Matrix ι (Fin n) ℤ) (r : Fin n → ℤ) : Prop :=
  r ≠ 0 ∧ univ.gcd (fun i ↦ (r i).natAbs) = 1 ∧ 0 ≤ realMat D *ᵥ realVec r ∧
    ∀ x y : Fin n → ℝ, 0 ≤ realMat D *ᵥ x → 0 ≤ realMat D *ᵥ y →
      x + y = realVec r → ∃ t : ℝ, 0 ≤ t ∧ x = t • realVec r

/-- Lemma 3.2(d), after the matrix assertion of part (a). -/
structure ChartRays [Fintype ι] (D : Matrix ι (Fin n) ℤ) : Prop where
  bijection : Set.BijOn (D *ᵥ ·) {r | PrimitiveExtremeRay D r}
    {q | Circuit (columns D) q ∧ 0 ≤ q}
  binary : ∀ r, PrimitiveExtremeRay D r → ∀ i, (D *ᵥ r) i = 0 ∨ (D *ᵥ r) i = 1
  realDecomposition : ∀ x, 0 ≤ realMat D *ᵥ x →
    ∃ (k : ℕ) (r : Fin k → Fin n → ℤ) (w : Fin k → ℝ),
      (∀ i, PrimitiveExtremeRay D (r i) ∧ 0 < w i) ∧
      (∑ i, w i • realVec (r i)) = x
  integralDecomposition : ∀ x : Fin n → ℤ, 0 ≤ D *ᵥ x →
    ∃ s : Multiset (Fin n → ℤ), (∀ r ∈ s, PrimitiveExtremeRay D r) ∧ s.sum = x

end GroupOptimization.TrimodularIP
