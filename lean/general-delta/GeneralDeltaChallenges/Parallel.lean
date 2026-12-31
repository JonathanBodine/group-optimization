import GeneralDeltaChallenges.Potential
import GeneralDeltaChallenges.CopyStep

/-! # Disjoint sums of equation spaces on complementary column sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open Gain

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N))

def Separable : Prop := ∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 →
  realMatrix T *ᵥ (fun i ↦ if i ∈ B then x i else 0) = 0

def Parallel (P Q : Family) : Family := fun N X ↦
  ∃ h : ℕ, ∃ T : Matrix (Fin h) (Fin N) ℤ, Cap.rowSpace T = X ∧
    ∃ B : Finset (Fin N), Separable T B ∧ Fits P (restrictCols B T) ∧
      Fits Q (restrictCols (univ \ B) T)

def ParallelCopies : Prop := ∀ P Q : Family,
  CopyClosed P → CopyClosed Q → CopyClosed (Parallel P Q)

def ParallelRestriction : Prop := ∀ P Q : Family,
  RestrictClosed P → RestrictClosed Q → RestrictClosed (Parallel P Q)

def PureWire (q A : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (D : Wiring V N),
    D.Represents T ∅ ∧ D.Grounded A ∧ D.graph.Pack univ q

def Pure (q A : ℕ) : Family := fun N X ↦
  ∃ h : ℕ, ∃ T : Matrix (Fin h) (Fin N) ℤ, Cap.rowSpace T = X ∧ PureWire T q A

def PureAny (q : ℕ) : Family := fun N X ↦ ∃ A, Pure q A N X

def PureCopies : Prop := ∀ q, CopyClosed (PureAny q)
def PureRestriction : Prop := ∀ q A, RestrictClosed (Pure q A)

def PureJoin : Prop := ∀ q A, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (B : Finset (Fin N)), Separable T B → Fits TUFamily (restrictCols B T) →
      Fits (Pure q A) (restrictCols (univ \ B) T) → Fits (Potential q A) T

end GroupOptimization.GeneralDeltaIP.Flow
