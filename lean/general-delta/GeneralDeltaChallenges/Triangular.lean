import GeneralDeltaChallenges.Regularity

/-!
# Binary triangular lists

We follow facts d5d55a08595b44fd and 2adcffdd0703a29d, transposing their
matrix so that labels index columns as in `Cap.Presents`. A cocycle is
recorded by its row coefficients, unique for a full binary row basis.
The disjointness and pairing tests impose no conditions below the diagonal.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix

variable {ι : Type} {r k : ℕ}

/-- An integral lift of a basis of the binary space on the same labels. -/
def Lifts (A : Matrix (Fin r) ι ℤ) (U : Submodule (ZMod 2) (ι → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row ∧ Binary.rowSpace A = U

/-- Binary word read by a row parameter. -/
def cocycle (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod 2) : ι → ZMod 2 :=
  t ᵥ* A.map (Int.castRingHom (ZMod 2))

/-- Disjoint supports, with the vanishing condition on the second word. -/
def Apart (x y : ι → ZMod 2) : Prop := ∀ e, x e ≠ 0 → y e = 0

/-- The integral representative with entries in {0,1}. -/
def digits (x : ι → ZMod 2) : ι → ℤ := fun e => (x e).val

variable [Fintype ι]

/-- For a cycle all entries of the matrix product are even. -/
def halfCycle (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) : Fin r → ℤ :=
  fun i => (A *ᵥ digits x) i / 2

/-- The pairing is used on a cycle and a disjoint cocycle. Its formula is
total to simplify restrictions to rectangles of disjoint pairs. -/
def pairing (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2) : ZMod 2 :=
  t ⬝ᵥ (fun i => (halfCycle A x i : ZMod 2))

/-- A length-`k` triangular list on a fixed lift. -/
structure IsList (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod 2) (t : Fin k → Fin r → ZMod 2) : Prop where
  cycle : ∀ i, x i ∈ Binary.dual (Binary.rowSpace A)
  apart : ∀ i j, i ≤ j → Apart (x i) (cocycle A (t j))
  diagonal : ∀ i, pairing A (x i) (t i) ≠ 0
  upper : ∀ i j, i < j → pairing A (x i) (t j) = 0

/-- The greatest length on this lift. We prove attainment on every lift. -/
def maxLength (A : Matrix (Fin r) ι ℤ) : ℕ :=
  sSup {k : ℕ | ∃ x : Fin k → ι → ZMod 2, ∃ t, IsList A x t}

/-- The minimum over all integral lifts of binary bases. -/
def tau (U : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  sInf {m : ℕ | ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), Lifts A U ∧ maxLength A = m}

end GroupOptimization.GeneralDeltaIP.Triangular
