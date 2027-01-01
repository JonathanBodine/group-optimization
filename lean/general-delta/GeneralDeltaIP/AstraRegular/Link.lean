import GeneralDeltaIP.AstraRegular.Valuation
import GeneralDeltaIP.AstraRegular.Transfer
import GeneralDeltaIP.AstraRegular.Extension
import GeneralDeltaIP.AstraRegular.Subadd

/-! # Linking pairing, Theorem 5.9 -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link

open Triangular

theorem laws : Laws := by
  intro E _ U
  refine ⟨sigma_le_tau U,sigma_eq_zero_iff,tau_eq_zero_iff,
    fun _ h ↦ h.le_sigma.trans (sigma_le_tau U),?_⟩
  intro I _ V
  exact ⟨fun minor ↦ ⟨sigma_minor_le minor,tau_minor_le minor⟩,
    (Cross.subadd U V).antisymm (Cross.superadd U V)⟩

theorem linking : Linking := ⟨valuation,transfer,extension,laws⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
