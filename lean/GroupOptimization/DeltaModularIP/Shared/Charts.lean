module

public import Challenges.DeltaModularIP.Shared.Charts

@[expose] public section

namespace GroupOptimization.DeltaModularIP.Disk

variable {R C I J : Type} {n : ℕ}

/-- Lemma 9.4 (Uniform alternative over bases). With W the row space of R and H taking the rows
of R to those of Y, the rows H(v i) for i in the coordinate basis D are the rows of R_D⁻¹Y. -/
def IsSparseBasis (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  basis W D ∧ sparseOnUnits W H D k

/-- Lemma 9.4 (Uniform alternative over bases). The laminar alternative on a coordinate basis. -/
def IsLaminarBasis (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  basis W D ∧ laminarOnUnits W H D k

/-- Lemma 9.4(2) (Uniform alternative over bases). For a finite chart, H sends the unit
preimages on D to the rows of the chart. The sparse test uses their cyclic differences.
Each row test in `uniform` has a separate `basis W D` hypothesis, so it is equivalent there
to the corresponding `IsSparseBasis` or `IsLaminarBasis` predicate. This equivalence holds
for arbitrary J and includes the empty basis of the zero space. -/
theorem uniform_iff (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits (Fin n)) (k φ : ℕ) :
    uniform W H k φ ↔
      let Δ := (columnDiff n).comp H
      (∀ D, basis W D → IsSparseBasis W Δ D k ∨ IsLaminarBasis W H D k) →
        (∀ D, basis W D → IsSparseBasis W Δ D k) ∨
        (∀ D, basis W D → IsLaminarBasis W H D (k+φ+1)) := by
  simp (config := { contextual := true }) [uniform, IsSparseBasis, IsLaminarBasis]

end GroupOptimization.DeltaModularIP.Disk
