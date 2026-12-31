import GeneralDeltaChallenges.CopyStep
import GeneralDeltaIP.Replication.Spectrum

/-! # Copying the regular core

A surjection on the columns restricts to a surjection from the
preimage of the core onto the original core. Reading the restricted
matrix along this induced map preserves its normalized minor bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Replication

theorem core_copy_regular {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}
    (reg : Fits TUFamily (restrictCols B T)) (π : Fin n → Fin N) (surj : Function.Surjective π) :
    Fits TUFamily (restrictCols (univ.filter fun i ↦ π i ∈ B) (T.submatrix id π)) := by
  let C := univ.filter fun i ↦ π i ∈ B
  let b := B.orderEmbOfFin rfl
  let c := C.orderEmbOfFin rfl
  have mem (i) : π (c i) ∈ Set.range b := by
    rw [show Set.range b = (B : Set (Fin N)) from range_orderEmbOfFin _ _]
    exact (mem_filter.mp (C.orderEmbOfFin_mem rfl i)).2
  choose f eq using mem
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨x, hx⟩ := surj (b j)
    have inC : x ∈ Set.range c := by
      rw [show Set.range c = (C : Set (Fin n)) from range_orderEmbOfFin _ _]
      exact mem_filter.mpr ⟨mem_univ _, hx.symm ▸ B.orderEmbOfFin_mem rfl j⟩
    obtain ⟨i, rfl⟩ := inC
    exact ⟨i, b.injective ((eq i).trans hx)⟩
  have same : restrictCols C (T.submatrix id π) = (restrictCols B T).submatrix id f := by
    ext i j
    exact congrArg (T i) (eq j).symm
  have span : Cap.rowSpace ((restrictCols B T).submatrix id f) =
      copies (Cap.rowSpace (restrictCols B T)) f := span_read _ _
  rw [same, Fits, TUFamily, span, rho_copies onto]
  exact reg

end GroupOptimization.GeneralDeltaIP.Gain
