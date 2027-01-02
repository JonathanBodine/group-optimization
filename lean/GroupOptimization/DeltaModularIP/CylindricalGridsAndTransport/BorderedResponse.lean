import Challenges.DeltaModularIP.Shared.BoundarySystems
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Border.Pivot
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Equation (9.1) (Bordered condition). Under the standing bordered hypothesis
of Theorem 9.1, every nonempty nonsingular square block has nonzero response.
Use the same index type for the two lists so that the inverse is a square matrix. -/
theorem borderedResponse [Fintype R] [Fintype C] [Fintype I] [Fintype J]
    (A : Matrix R C (ZMod 2)) (Yin : Matrix R I (ZMod 2)) (Yout : Matrix J C (ZMod 2))
    (hb : Bordered A Yin Yout) {L : Type} [Fintype L] [Nonempty L]
    (p : L ↪ R) (q : L ↪ C) (hinv : IsUnit (A.submatrix p q).det) :
    Yout.submatrix id q * (A.submatrix p q)⁻¹ * Yin.submatrix p id ≠ 0 := by
  intro zero
  apply Shared.Border.pickValid ⟨A.row, Yin.row, Yout.col⟩
    p q hb p.injective q.injective (id : L → L) (id : L → L) injective_id injective_id
  let B := A.submatrix p q
  refine ⟨inferInstance, rfl, ?_, ?_⟩
  · intro x hx
    apply Matrix.vecMul_injective_of_isUnit (B.isUnit_iff_isUnit_det.mpr hinv)
    exact hx.trans (Matrix.zero_vecMul B).symm
  · intro t
    refine ⟨(Yout.submatrix id q * B⁻¹).row t, ?_, ?_⟩
    · exact congrArg (fun M ↦ Matrix.row M t)
        (B.nonsing_inv_mul_cancel_right (Yout.submatrix id q) hinv)
    · exact congrArg (fun M ↦ Matrix.row M t) zero

end GroupOptimization.DeltaModularIP.Disk
end
