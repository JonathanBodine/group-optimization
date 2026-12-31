import GeneralDeltaIP.WingSpace.Joint
import GeneralDeltaIP.WingSigns.Results
import GeneralDeltaIP.WingCopies.Results
import GeneralDeltaIP.Saturation.Regular

/-! # Closure and regular members of the wing family

The link set remains fixed under column operations, so the packing
parameter is unchanged. Regular spaces use no export coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Finset Cap Gain

theorem wingCopies : WingCopies := by
  intro s N n h T fit σ hs π _
  obtain ⟨a, b, I, t, M, P, D, pack, eq⟩ := fit
  obtain ⟨E, links⟩ := D.signed σ hs
  obtain ⟨F, same⟩ := E.copies π
  exact ⟨a, b, I, t, _, _, F, by rwa [same, links], read_joint (sign_joint eq σ) π⟩

theorem wingRestriction : WingRestriction := by
  intro s N h T fit B
  obtain ⟨a, b, I, t, M, P, D, pack, eq⟩ := fit
  obtain ⟨E, links⟩ := D.copies (B.orderEmbOfFin rfl)
  exact ⟨a, b, I, t, _, _, E, by rwa [links], read_joint eq _⟩

theorem wingRegular : WingRegular := by
  intro s N X regular
  obtain ⟨h, M, _, pres, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (L := X) (rho_le_iff.mp regular)
  obtain ⟨D, pack⟩ := trivialWings M tu s
  refine ⟨h, 0, Unit, inferInstance, M, 0, D, pack, ?_⟩
  rw [pres.2]
  simp [rowSpace]

end GroupOptimization.GeneralDeltaIP.Flow
