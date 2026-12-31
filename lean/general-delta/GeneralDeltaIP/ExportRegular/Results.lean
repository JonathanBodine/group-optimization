import GeneralDeltaIP.ExportRegular.Minors
import GeneralDeltaIP.Complement.Selection
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.StackedBound.Pivot
import GeneralDeltaIP.ThinTransport.Results

/-! # Regularity from circuit exports

Keep independent private rows and complete them by public rows.
The private kernel is unchanged, and projecting the exports onto the
selected rows preserves total unimodularity. The full minor estimate
for this presentation bounds the cap of the joint row space.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Circuits Cap Gain

private theorem select_exports {N h r t s : ℕ} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ} {U : Matrix (Fin t) (Fin N) ℤ}
    (exports : TUExports M P) (eq : rowSpace U = rowSpace M) (f : Fin s → Fin r) :
    TUExports U (P.submatrix f id) := by
  have ker : null U = null M := by
    ext x
    exact ⟨fun h ↦ real_kernel_mono eq.ge h, fun h ↦ real_kernel_mono eq.le h⟩
  intro J inst z hz
  rw [ker] at hz
  exact (exports z hz).submatrix f id

theorem exportRegular : ExportRegular := by
  intro N h r M P tu exports
  obtain ⟨t, g, basis⟩ := exists_presentation_submatrix M
  let U := M.submatrix g id
  have add := Complement.correct U P basis.1
  let Q := Complement.extra U P
  have pres : Presents (stack U Q) (rowSpace M ⊔ rowSpace P) :=
    ⟨add.full, add.span.trans (congrArg (· ⊔ rowSpace P) basis.2)⟩
  have sub : TUExports U Q := by
    obtain ⟨f, hf⟩ := add.selected
    unfold Q
    rw [hf]
    exact select_exports exports basis.2 f
  apply rho_le_iff.mpr
  refine ⟨_, _, pres, fun I ↦ (Nat.div_le_self _ _).trans ?_⟩
  rw [magnitude, ← StackedBound.pivot_det]
  exact Export.minors (tu.submatrix g id) sub _

end GroupOptimization.GeneralDeltaIP.Flow
