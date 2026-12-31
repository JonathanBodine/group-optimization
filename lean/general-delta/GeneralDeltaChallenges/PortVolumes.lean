import GeneralDeltaChallenges.Schur
import GeneralDeltaChallenges.PortAttain

/-! # Column sets for comparing triangular interfaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {ι E : Type} [Fintype ι] [DecidableEq ι]

/-- Every nonzero determinant measured using columns from a set. -/
def volumes (D : Set (ι → ℚ)) : Set ℚ :=
  {d | d ≠ 0 ∧ ∃ M : Matrix ι ι ℚ, (∀ j, M.col j ∈ D) ∧ |M.det| = d}

def permits (D : Set (ι → ℚ)) (z : ι → ℚ) := z = 0 ∨ z ∈ D ∨ -z ∈ D

def VolumeRange : Prop :=
  ∀ {ι E : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι E ℚ),
    volumes (Set.range M.col) = magnitudes M

def Permitted : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ} {D : Set (ι → ℚ)},
    M.det ≠ 0 → (∀ j, permits D (M.col j)) → |M.det| ∈ volumes D

def trio (u v : ι → ℚ) : Fin 3 → ι → ℚ := ![u,v,u+v]

def TwoOfThree (W : Set (ι → ℚ)) (u v : ι → ℚ) :=
  ∃ a b, a ≠ b ∧ permits W (trio u v a) ∧ permits W (trio u v b)

def Exchange : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℚ)
    {W S : Set (ι → ℚ)} (M : Matrix ι ι ℚ),
    TwoOfThree W u v → M.det ≠ 0 → (∀ j, M.col j ∈ Set.range (trio u v) ∪ S) →
    (∃ i j, i ≠ j ∧ M.col i ∈ Set.range (trio u v) ∧ M.col j ∈ Set.range (trio u v)) →
    |M.det| ∈ volumes (W ∪ S)

end GroupOptimization.GeneralDeltaIP.PortMinor
