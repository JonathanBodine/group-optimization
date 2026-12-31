import GeneralDeltaIP.Lipschitz.Step
import GeneralDeltaIP.Lipschitz.Dual
import GeneralDeltaIP.Lipschitz.Metric

/-! # The two Lipschitz estimates and distance lower bounds -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary

variable {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2))

theorem tau_lipschitz : tau U ≤ tau W + codimSum U W :=
  lipschitz_of_insert tau (fun _ _ hv => tau_insert hv) tau_dual U W

theorem sigma_lipschitz : sigma U ≤ sigma W + codimSum U W :=
  lipschitz_of_insert sigma (fun _ _ hv => sigma_insert hv) sigma_dual U W

theorem tau_le_regularCost : tau U ≤ regularCost U := by
  obtain ⟨R, hr, he⟩ := exists_min_cost U
  simpa only [tau_eq_zero_iff.mpr hr, zero_add, he] using tau_lipschitz U R

theorem sigma_le_regularCost : sigma U ≤ regularCost U :=
  (sigma_le_tau U).trans (tau_le_regularCost U)

theorem tau_le_twice_regularDistance : tau U ≤ 2 * regularDistance U :=
  (tau_le_regularCost U).trans (regularCost_le_twice_regularDistance U)

theorem sigma_le_twice_regularDistance : sigma U ≤ 2 * regularDistance U :=
  (sigma_le_regularCost U).trans (regularCost_le_twice_regularDistance U)

theorem lipschitzBounds : LipschitzBounds :=
  fun U W => ⟨tau_lipschitz U W, sigma_lipschitz U W, sigma_dual U, tau_le_regularCost U,
    sigma_le_regularCost U, tau_le_twice_regularDistance U, sigma_le_twice_regularDistance U⟩

end GroupOptimization.GeneralDeltaIP.Triangular
