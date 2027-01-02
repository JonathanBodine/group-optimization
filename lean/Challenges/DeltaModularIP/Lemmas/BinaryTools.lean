module

public import Challenges.DeltaModularIP.Shared.Reduction
public import Challenges.DeltaModularIP.Shared.SignedLifts

/-!
# Appendix B. Proofs of the binary tools of Part II

As in Section 5.5, elements index rows of a lift and the columns give a basis modulo p.
In Appendix B.1 the entries may be any rationals whose reduced denominators are prime to p.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module

variable {E : Type} {n : ℕ}

open BinaryTools

variable [Fintype E]

/-- Claim B.A (Lifts of cycles). Under the standing assumptions of Appendix B.1 for
Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. Any lift of the cycle x
supported where the cocycle y vanishes, and any lift of its parameter, give the pairing. -/
theorem liftsOfCycles {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    (x y : E → ZMod p) (hx : x ∈ dual V) (hy : y ∈ V)
    (xHat : E → ℚ) (hxHat : VectorLift xHat x) (hd : Disjoint (support xHat) (support y))
    (tLift : Fin n → ℚ) (htLift : VectorLift tLift (parameter A y)) :
    lk A x y = reduceRat p ((xHat ⬝ᵥ (A *ᵥ tLift)) / p) := by
  sorry

/-- Claim B.B (Changes of columns). Under the standing assumptions of Appendix B.1 for
Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. A column change Q over 𝒪
with unit determinant preserves the lift property, cycles, cocycles and linking pairing.
Each maximal minor, indexed by n distinct rows in order, is multiplied by det Q. -/
theorem changesOfColumns {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hQ : PrimeToDenominators p Q)
    (hunit : reduceRat p Q.det ≠ 0) :
    LocalLift (A * Q) V ∧
      dual (cocycles p (A * Q)) = dual (cocycles p A) ∧
      cocycles p (A * Q) = cocycles p A ∧
      (∀ x ∈ dual V, ∀ y ∈ V, Disjoint (support x) (support y) → lk (A * Q) x y = lk A x y) ∧
      ∀ J : Fin n ↪ E, ((A * Q).submatrix J id).det = (A.submatrix J id).det * Q.det := by
  sorry

/-- Claim B.C (Bilinearity on rectangles). Under the standing assumptions of Appendix B.1
for Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. When every cycle in
the first list is disjoint from every cocycle in the second, the pairing of two linear
combinations expands as the double sum of their pairings. -/
theorem bilinearityOnRectangles {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    {a b : ℕ} (x : Fin a → E → ZMod p) (y : Fin b → E → ZMod p)
    (hx : ∀ i, x i ∈ dual V) (hy : ∀ j, y j ∈ V)
    (hd : ∀ i j, Disjoint (support (x i)) (support (y j)))
    (α : Fin a → ZMod p) (ν : Fin b → ZMod p) :
    lk A (∑ i, α i • x i) (∑ j, ν j • y j) =
      ∑ i, ∑ j, α i * ν j * lk A (x i) (y j) := by
  sorry

/-- Lemma B.1 (Signed lifts). The signed lifts of V are exactly the rational row spaces of
TU matrices giving V modulo two. Thus V is regular exactly when it has a signed lift.
Every signed lift has the same projection dimension as V on every set of coordinates. -/
theorem signedLifts (V : BinarySpace E) :
    (∀ U : RationalSpace E, SignedLift V U ↔
      ∃ (m : ℕ) (T : Matrix (Fin m) E ℤ), TU T ∧ row₂ T = V ∧ row T = U) ∧
    (Regular V ↔ ∃ U, SignedLift V U) ∧
    ∀ U : RationalSpace E, SignedLift V U →
      ∀ X : Set E, finrank ℚ (proj U X) = finrank (ZMod 2) (proj V X) := by
  sorry

end GroupOptimization.DeltaModularIP
