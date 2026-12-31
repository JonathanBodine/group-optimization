import GeneralDeltaChallenges.Normal
import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Pricing.WeightsMath
import GroupOptimization.GroupConstrainedIP.Lemmas.BasisMinors
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse

/-!
# Exact division for a bounded pivot normalization

Use Paper II's greedy scan on the transpose. The denominator of each
entry in pivot coordinates divides the primitive pivot magnitude. Hence
multiplication by the factorial of the cap suffices for all columns.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Normal

open Polyhedra Matrix IP GroupConstrainedIP Pricing

variable {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)

include h in
theorem rank : (overQ H)ᵀ.rank = p := by
  rw [rank_eq_finrank_span_cols, col_transpose, finrank_span_eq_card h, Fintype.card_fin]

def cols : Fin p → Fin n := Greedy.order (overQ H)ᵀ ∅ (rank h)

def block : Mat ℤ p p := H.submatrix id (cols h)

theorem nonsingular : (block h).det ≠ 0 := by
  rw [← det_transpose, ← Int.cast_ne_zero (α := ℚ), IP.Lattice.Inverse.detCast,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ (rank h)).2

def matrix (D : ℕ) {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row) :
    Mat ℤ p n :=
  ((D.factorial : ℤ) • (IP.Lattice.numerator (block h) * H)).map
    (fun x ↦ x / ((block h).det.natAbs : ℤ))

def demand (D : ℕ) {p n : ℕ} {H : Mat ℤ p n} (h : LinearIndependent ℚ (overQ H).row)
    (b : Vec ℤ p) : Vec ℤ p := fun i ↦
  ((D.factorial : ℤ) • (IP.Lattice.numerator (block h) *ᵥ b)) i / ((block h).det.natAbs : ℤ)

variable {D g a : ℕ} {I : Center.Data} (u : Eligible D g a I)

abbrev data : Center.Data :=
  replaceEquations I (matrix D u.full) (demand D u.full I.sys.b)

def Ready : Prop :=
  ∀ i, ((block u.full).det.natAbs : ℤ) * (data u).sys.b i =
      ((D.factorial : ℤ) • (IP.Lattice.numerator (block u.full) *ᵥ I.sys.b)) i ∧
    |(data u).sys.b i| ≤ ((I.n * (D.factorial * D) : ℕ) : ℤ)

end GroupOptimization.GeneralDeltaIP.Normal
