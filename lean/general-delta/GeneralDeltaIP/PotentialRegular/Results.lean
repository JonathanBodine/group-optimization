import GeneralDeltaIP.PotentialRegular.Expansion
import GeneralDeltaIP.PotentialRegular.Stack
import GeneralDeltaIP.Mirror.Packing
import GeneralDeltaIP.BalancedSheets.Results

/-! # Regularity when there are no negative closed walks

The packing hypothesis permits a coherent orientation covering all
literal pairs. Its pulse rows and a padded TU basis of the regular
core together give a TU presentation of the perpendicular of the
equation space.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset PotentialRegular

theorem potentialRegular : PotentialRegular := by
  intro N h A T wired
  obtain ⟨V, finite, D, B, rep, _, pack⟩ := wired
  have stable := Mirror.Stable.univ D.graph
  obtain ⟨X, _, coh, orient, _⟩ := balancedSheets D.graph univ stable (pack.zero stable)
  have cover (v : V) : v ∈ X ∨ D.rev v ∈ X := orient v (mem_univ _)
  obtain ⟨r, M, _, rows, tu, _⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (Cap.atMost_dual_iff.mpr (Cap.rho_le_iff.mp rep.2.1))
  apply PotentialRegular.regular _ (stack_tu rep.1 coh tu)
  · rintro (j|v)
    · exact core_inside rows.2 j
    exact pulses_inside (X := X) rep v
  intro x ker y zero
  obtain ⟨u, p, onB, eq, odd, rfl⟩ := (rep.2.2 _).mp ker
  have left := core_orthogonal rows.2 (y := y) (fun j ↦ zero (.inl j)) onB eq
  have right := pulses_orthogonal cover (y := embed y) (fun v ↦ zero (.inr v)) odd
  rw [add_dotProduct, left, right, zero_add]

end GroupOptimization.GeneralDeltaIP.Gain
