import GeneralDeltaChallenges.PortReplace
import GeneralDeltaChallenges.Display

/-! # Eliminating one private block in the presence of arbitrary remaining columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E Y : Type} {p t q : ℕ}

def namedMatrix (u v : ι → ℚ) : Matrix ι (Fin 3) ℚ := (Matrix.of (trio u v))ᵀ

def padded (t q : ℕ) : (Fin t → ℚ) →ₗ[ℚ] (Fin t ⊕ Fin q → ℚ) where
  toFun x := Sum.elim x 0
  map_add' _ _ := by ext (i|i) <;> simp
  map_smul' _ _ := by ext (i|i) <;> simp

def Collapse : Prop :=
  ∀ {E Y : Type} [Fintype E] {p t q : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ C : Matrix (Fin t ⊕ Fin q) Y ℚ,
    magnitudes (Schur.block A B C) =
      magnitudes ((namedMatrix (padded t q u) (padded t q v)).fromCols C)

def Substitute : Prop :=
  ∀ {E Y : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ C : Matrix (Fin t) Y ℚ,
    magnitudes (fromBlocks A 0 B C) = magnitudes ((namedMatrix u v).fromCols C)

def Spectra : Prop :=
  ∀ {E Y : Type} [Fintype E] [Fintype Y] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ C : Matrix (Fin t) Y ℚ,
    LinearIndependent ℚ ((namedMatrix u v).fromCols C).row →
    LinearIndependent ℚ (fromBlocks A 0 B C).row ∧
    Cap.spectrum (Display.space (fromBlocks A 0 B C)) =
      Cap.spectrum (Display.space ((namedMatrix u v).fromCols C)) ∧
    Cap.rho (Display.space (fromBlocks A 0 B C)) =
      Cap.rho (Display.space ((namedMatrix u v).fromCols C))

end GroupOptimization.GeneralDeltaIP.PortMinor
