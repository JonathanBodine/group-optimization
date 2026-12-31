import GeneralDeltaIP.ExportPin.Pad
import GeneralDeltaIP.ExportSigning.Results

/-!
# Pinning the one switched center functional

Small exports persist on zero pins. Once the switched row sum
vanishes on the remaining private kernel all its circuit exports
are directed. The regularity argument can then use any basis on
the remaining columns.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain Gain.RaiseSheet

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}

theorem pin_export (joint : ExportRegular) : ExportPin := by
  intro N h r M P k tu size top bot η signs bound
  obtain ⟨S,small,kill⟩ := pinFunctional M (η ᵥ* P) k tu top
    (by rw [← dotProduct_mulVec,bot,dotProduct_zero])
    (by intro x box ker; rw [← dotProduct_mulVec]; exact bound x box ker)
  let F := (univ : Finset (Fin N)) \ S
  refine ⟨S,small,joint _ _ (tu.submatrix _ _) (exportSigning _ _ (size.restrict F)
    ⟨η,signs,?_⟩)⟩
  intro z hz
  have ker := mem_null.mp hz.elementary.mem
  rw [← pad_reading,dotProduct_mulVec]
  exact kill (pad F z) ((pad_reading M z).trans ker)
    (fun i hi ↦ off z i fun mem ↦ (mem_sdiff.mp mem).2 hi)

end GroupOptimization.GeneralDeltaIP.Flow
