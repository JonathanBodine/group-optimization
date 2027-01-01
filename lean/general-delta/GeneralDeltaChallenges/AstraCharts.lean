import GeneralDeltaChallenges.AstraBoxes
import GeneralDeltaChallenges.Paper2ShortFlag
import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-! # Lemma 2.4. Fundamental circuits and computing small bases and equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Chart

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Cap Saturation Module

variable {n r m : ℕ}

/-- The input consists only of a dimension, the format bit and the integral vectors. -/
def input (e : Bool) (B : Mat ℤ m n) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.bit e) (.integerMatrix B)))

def space (e : Bool) (B : Mat ℤ m n) :=
  if e then LinearMap.ker (overQ B).mulVecLin else Cap.rowSpace B

def SmallBases : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (q : ICode) (d f : ℕ), ∀ {m n : ℕ} (e : Bool) (B : Mat ℤ m n),
    AtMost (space e B) D →
    Runs q d f (n + m) (input e B) fun z ↦
      ∃ (k j : ℕ) (A : Mat ℤ k n) (Q : Mat ℤ j n),
        z = .pair (.integerMatrix A) (.integerMatrix Q) ∧
        Cap.Presents A (space e B) ∧ LinearMap.ker (overQ Q).mulVecLin = space e B ∧
        (∀ i t, (A i t).natAbs ≤ D) ∧ (∀ i t, (Q i t).natAbs ≤ D)

/-- We store the transposed chart. A lattice basis chooses the signs of
the normalized minors coherently throughout the formula. -/
def ChartLaw : Prop :=
  ∀ {r n : ℕ} (L : Submodule ℚ (Vec ℚ n)) (b : Basis (Fin r) ℤ (integralPoints L))
    (I : Fin r → Fin n),
    let A : Mat ℤ r n := Matrix.of fun i j ↦ (b i).val j
    let π := fun J : Fin r → Fin n ↦ (A.submatrix id J).det
    let P := ((overQ A).submatrix id I)⁻¹ * overQ A
    π I ≠ 0 →
    P.submatrix id I = 1 ∧
    (∀ i j, P i j = (π (Function.update I i j) : ℚ) / π I ∧
      ∃ z : ℤ, (π I : ℚ) * P i j = z ∧ z.natAbs ≤ rho L) ∧
    (∀ i, ∃ (c : Vec ℤ n) (t : ℚ), CircuitIn (intVec ℚ) L c ∧
      t ≠ 0 ∧ P.row i = t • intVec ℚ c)

def Charts : Prop := ChartLaw ∧ SmallBases

end GroupOptimization.GeneralDeltaIP.Astra.Chart
