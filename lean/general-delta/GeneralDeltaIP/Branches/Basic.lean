import GeneralDeltaIP.Branches.Agreement
import GeneralDeltaIP.Branches.Select
import GeneralDeltaIP.Kernels.Primitive
import GeneralDeltaIP.Normal.Basic

/-! # Bounded branches from a normalized comparison space

Clearing a chart gives bounded entries. Selecting rows in the quotient
preserves both these bounds and the bounds on binary right hand sides.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain

open Binary Matrix Module

theorem branches : Branches := by
  intro N D k L R hr hd
  obtain ⟨A, ha, -⟩ := Cap.exists_primitive_presentation R
  have hc : Cap.AtMost (Cap.rowSpace A) D := by
    rw [ha.2]
    exact Cap.rho_le_iff.mp hr
  have he := (Normal.presentation ha.1 hc).2.trans ha.2
  obtain ⟨j, f, hj, hsub, hs⟩ := Branches.select L (Normal.matrix D ha.1)
  rw [he] at hj hsub hs
  refine ⟨j, _, ?_, hj, fun i e => Normal.matrix_bound ha.1 hc (f i) e,
    hsub, hs, fun x hx i => Normal.image_bound ha.1 hc hx (f i), Branches.agree hs⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq L R
  unfold distance at hd
  omega

end GroupOptimization.GeneralDeltaIP.Gain
