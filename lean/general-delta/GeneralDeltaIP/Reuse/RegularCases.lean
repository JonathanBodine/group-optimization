import GeneralDeltaIP.Reuse.RegularMatroid
import GeneralDeltaIP.Reuse.RegularSolver

/-! # Unconditional subclasses of fixed-Δ integer programming -/

namespace GroupOptimization.GeneralDeltaIP

variable {Δ : ℕ}

/-- The input matrix itself need not be totally unimodular. -/
theorem solvesOn_regularRows (hΔ : 1 ≤ Δ) :
    SolvesOn fun I ↦ I.Promised Δ ∧ Regular.RegularRows (overQ I.A) :=
  (regularSolverAt hΔ 0).restrict fun _ _ h ↦ Instance.regularAfter_zero h

/-- One solver works for every common magnitude up to Δ. -/
theorem solvesOn_strictlyModular (hΔ : 1 ≤ Δ) :
    SolvesOn fun I ↦ I.Promised Δ ∧ I.StrictlyModular :=
  (solvesOn_regularRows hΔ).restrict fun _ h ↦
    ⟨h.1,Cap.regularRows_of_atMost_one (h.2.atMost_one h.1.1)⟩

/-- The same case expressed in terms of the rational dependency space. -/
theorem solvesOn_kernel_cap_one (hΔ : 1 ≤ Δ) :
    SolvesOn fun I ↦ I.Promised Δ ∧ Cap.AtMost I.kernel 1 :=
  (solvesOn_strictlyModular hΔ).restrict fun _ h ↦
    ⟨h.1,(Instance.strictlyModular_iff_kernel h.1.1).mpr h.2⟩

/-- The same program covers both few variables and few rows outside a
basis. The number of rows is otherwise unrestricted. -/
theorem solvesOn_boundedDimensions (hΔ : 1 ≤ Δ) (k : ℕ) :
    SolvesOn fun I ↦ I.Promised Δ ∧ (I.n ≤ k ∨ I.m ≤ I.n + k) :=
  (regularSolverAt hΔ k).restrict fun _ h hs ↦
    Instance.regularAfter_of_dimensions h.1 (by omega)

end GroupOptimization.GeneralDeltaIP
