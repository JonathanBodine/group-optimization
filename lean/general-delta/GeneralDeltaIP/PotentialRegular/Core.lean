import GeneralDeltaIP.PotentialRegular.Dual
import GeneralDeltaIP.RaiseSheet.Padding

/-! # The regular core in the original coordinates

Take an integral TU presentation of the perpendicular of the
restricted equations. Pad its rows by zero. Testing a supported
vector against a price uses just the restricted price, so the
perpendicularity statement survives this extension.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular

open Matrix Finset Cap RaiseSheet
open Binary (dual mem_dual dual_dual)

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {B : Finset (Fin N)} {A : Matrix (Fin r) (Fin B.card) ℤ}

def padded (B : Finset (Fin N)) (A : Matrix (Fin r) (Fin B.card) ℤ) : Matrix (Fin r) (Fin N) ℤ :=
  Matrix.of fun j ↦ pad B (A.row j)

theorem padded_off (j : Fin r) {i : Fin N} (hi : i ∉ B) : padded B A j i = 0 :=
  off (A.row j) i hi

theorem padded_col (j : Fin r) (i : Fin B.card) :
    padded B A j (B.orderEmbOfFin rfl i) = A j i := at_col _ _

private theorem supported (j : Fin r) : On B (realGain ((padded B A).row j)) := by
  intro i hi
  simp [realGain, padded_off j hi]

private theorem restrict_row (j : Fin r) :
    realGain ((padded B A).row j) ∘ B.orderEmbOfFin rfl = realGain (A.row j) := by
  funext i
  simp [realGain, padded_col]

theorem core_inside (rows : rowSpace A = dual (rowSpace (restrictCols B T))) (j) :
    realMatrix T *ᵥ realGain ((padded B A).row j) = 0 := by
  rw [← restrict_real T (supported j), restrict_row, ← embed_row, ← mem_kernel, ← rows]
  exact Submodule.subset_span ⟨j, rfl⟩

private theorem restrict_dot {u : Fin N → ℝ} (hu : On B u) (y : Fin N → ℚ) :
    u ⬝ᵥ embed y = (u ∘ B.orderEmbOfFin rfl) ⬝ᵥ embed (y ∘ B.orderEmbOfFin rfl) := by
  unfold dotProduct
  rw [← sum_subset (subset_univ B)
    (show ∀ i ∈ univ, i ∉ B → u i * embed y i = 0 from fun i _ hi ↦ by rw [hu i hi, zero_mul])]
  symm
  refine sum_bij (fun i _ ↦ B.orderEmbOfFin rfl i) (fun i _ ↦ B.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ he ↦ (B.orderEmbOfFin rfl).injective he) ?_ (fun _ _ ↦ rfl)
  intro i hi
  obtain ⟨j, rfl⟩ : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
  exact ⟨j, mem_univ _, rfl⟩

theorem core_orthogonal (rows : rowSpace A = dual (rowSpace (restrictCols B T)))
    {y : Fin N → ℚ} (zero : ∀ j, realGain ((padded B A).row j) ⬝ᵥ embed y = 0)
    {u : Fin N → ℝ} (hu : On B u) (ker : realMatrix T *ᵥ u = 0) :
    u ⬝ᵥ embed y = 0 := by
  rw [restrict_dot hu]
  apply orthogonal ((restrict_real T hu).trans ker)
  rw [← dual_dual (rowSpace (restrictCols B T)), ← rows, mem_kernel]
  funext j
  have eq := zero j
  rw [restrict_dot (supported j), restrict_row] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular
