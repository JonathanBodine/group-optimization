import GeneralDeltaIP.Normal.Basic
import GeneralDeltaIP.NormalizeCode.Basic
import TrimodularIP.SearchCode.Binary

/-! # Computing a bounded chart with a designated scalar pivot

A greedy column basis gives a square pivot. Multiply by its rational
inverse and the fixed factorial. The cap guarantees integrality of every
resulting register by the exact division identity in Normal.matrix_cast.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin
open GroupOptimization.GeneralDeltaIP.Normal (cols block)

private theorem chart_pivot {p n C : ℕ} {A : Matrix (Fin p) (Fin n) ℤ}
    (full : LinearIndependent ℚ (overQ A).row) (cap : Cap.AtMost (Cap.rowSpace A) C) :
    (Normal.matrix C full).submatrix id (cols full) =
      (C.factorial : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) := by
  have he := congrArg (fun B ↦ B.submatrix id (cols full)) (Normal.matrix_cast full cap)
  change overQ ((Normal.matrix C full).submatrix id (cols full)) =
    (C.factorial : ℚ) • ((overQ (block full))⁻¹ * overQ (block full)) at he
  rw [nonsing_inv_mul _ (Normal.unit full)] at he
  ext i j
  apply Int.cast_injective (α := ℚ)
  change overQ ((Normal.matrix C full).submatrix id (cols full)) i j = _
  rw [he]
  simp [Matrix.one_apply]

/-- Compute a presentation with all entries bounded solely in terms of the
cap, retaining a full square block equal to the factorial times identity. -/
theorem chartCode {Ω : Type} {src : Ω → Value} {n p : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ} (C : ℕ)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (n i)))
    (mat : Binary src (fun i ↦ .integerMatrix (A i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (A i)).row)
    (cap : ∀ i, Cap.rho (Cap.rowSpace (A i)) ≤ C) :
    ∃ K : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ,
      Binary src (fun i ↦ .integerMatrix (K i)) ∧
      ∀ i, Cap.rowSpace (K i) = Cap.rowSpace (A i) ∧
        (∀ a j, |K i a j| ≤ ((C.factorial * C : ℕ) : ℤ)) ∧
        ∃ I, (K i).submatrix id I =
          (C.factorial : ℤ) • (1 : Matrix (Fin (p i)) (Fin (p i)) ℤ) := by
  have bound := fun i ↦ Cap.rho_le_iff.mp (cap i)
  refine ⟨fun i ↦ Normal.matrix C (full i),?_,fun i ↦
    ⟨(Normal.presentation (full i) (bound i)).2,Normal.matrix_bound (full i) (bound i),
      cols (full i),chart_pivot (full i) (bound i)⟩⟩
  refine Binary.map seed (dim.pair mat) fun E g ↦ ?_
  have ha : SP E (fun i ↦ .mat (overQ (A i))) := g.snd
  have tr := ha.transposed g.fst
  have order := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have pivot : SP E (fun i ↦ .mat (overQ (block (full i)))) := ha.pickColumns order
  have inv := pivot.invertQ fun i ↦ (Normal.unit (full i)).ne_zero
  have scaled := (inv.matrixMul ha g.fst).matrixScale (Run.const E C.factorial).castQ
  exact scaled.congr fun i ↦ congrArg Value.mat (Normal.matrix_cast (full i) (bound i)).symm

end GroupOptimization.GeneralDeltaIP.Gain
