import GeneralDeltaIP.Triangular.Chart
import GeneralDeltaIP.Triangular.Duality
import GeneralDeltaIP.Regularity.Lift

/-!
# Zero triangular length characterizes regularity

In the forward direction use an optimal lift. Its disjoint pairing vanishes,
which excludes all full determinants congruent to two modulo four.
The signed chart criterion then gives a TU representative. This replaces
the argument by successive exchanges of rational bases in d5d55a08595b44fd.
In the reverse direction any TU presentation gives a cap-one rational
lift, so the logarithmic bound forces the minimum list length to vanish.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Saturation

variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Lifts.regular_of_zero (h : Lifts A U) (hz : maxLength A = 0) : Regular U := by
  obtain ⟨I, hI⟩ := exists_odd_minor h.1
  rw [← h.2]
  exact regular_of_four_dvd hI (four_dvd_det_of_even hz)

theorem tau_eq_zero_iff : tau U = 0 ↔ Regular U := by
  constructor
  · intro hz
    obtain ⟨_, _, hA, he⟩ := exists_optimal U
    exact hA.regular_of_zero (he.trans hz)
  · intro hu
    obtain ⟨L, hc, rfl⟩ := hu.exists_lift
    exact Nat.eq_zero_of_le_zero (by simpa using tau_modTwo_le_log hc)

@[simp] theorem regular_dual_iff : Regular (dual U) ↔ Regular U := by
  rw [← tau_eq_zero_iff, tau_dual, tau_eq_zero_iff]

end GroupOptimization.GeneralDeltaIP.Triangular
