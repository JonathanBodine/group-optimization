import GeneralDeltaChallenges.PortVolumes

/-! # Fundamental dependencies after clearing a private basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}

def dependencies (A : Matrix (Fin p) E ℚ) := LinearMap.ker A.mulVecLin

def basisAt (A : Matrix (Fin p) E ℚ) (I : Fin p → E) := (A.submatrix id I).det ≠ 0

def OnBasis (I : Fin p → E) (j : E) (x : E → ℚ) :=
  x j = 1 ∧ j ∉ Set.range I ∧ support x ⊆ insert j (Set.range I)

def Fundamental : Prop :=
  ∀ {E : Type} [Fintype E] {p : ℕ} (A : Matrix (Fin p) E ℚ) (I : Fin p → E),
    basisAt A I → ∀ j ∉ Set.range I,
      ∃ x, atom (dependencies A) x ∧ OnBasis I j x

def Extend : Prop :=
  ∀ {E : Type} [Fintype E] {p : ℕ} (A : Matrix (Fin p) E ℚ),
    LinearIndependent ℚ A.row → ∀ x, atom (dependencies A) x → ∀ j, x j = 1 →
      ∃ I, basisAt A I ∧ OnBasis I j x

def Clear : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ)
    (I : Fin p → E), basisAt A I →
    (∀ i, (residual A B I).col (I i) = 0) ∧
    (∀ x ∈ dependencies A, residual A B I *ᵥ x = B *ᵥ x) ∧
    ∀ j x, x ∈ dependencies A → OnBasis I j x → (residual A B I).col j = B *ᵥ x

end GroupOptimization.GeneralDeltaIP.PortMinor
