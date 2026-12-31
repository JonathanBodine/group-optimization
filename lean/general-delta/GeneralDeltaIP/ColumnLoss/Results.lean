import GeneralDeltaChallenges.ColumnLoss
import GeneralDeltaIP.Physical.Basic
import GeneralDeltaIP.Saturation.Minors

/-! # Bounding binary column loss by a full minor

All rows of the chosen minor reduce into the binary row space of the
input. Its codimension gives a power of two dividing the determinant.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix

theorem columnLoss : ColumnLoss := by
  intro D I h
  obtain ⟨r,ne,_⟩ := exists_physical_minor (A := I.A) h.1
  let B := I.A.map (Int.castRingHom (ZMod 2))
  have loss := Saturation.corank_le_log_det (I.A.submatrix r id)
    (Submodule.span (ZMod 2) (Set.range B.row))
    (fun i ↦ Submodule.subset_span ⟨r i,rfl⟩) ne
  rw [Fintype.card_fin, ← rank_eq_finrank_span_row] at loss
  exact Nat.sub_le_iff_le_add'.mp (loss.trans (Nat.log_mono_right (h.2 r)))

end GroupOptimization.GeneralDeltaIP.Gain.Reading
