import GeneralDeltaChallenges.PortExport
import GeneralDeltaIP.PortIntegral.Results

/-! # Passing from the integral circuit API to rational dependencies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

open Circuits

theorem circuitAtom : CircuitAtom := by
  intro E R _ T z hz
  obtain ⟨i,h⟩ := exists_coord (realVec_eq_zero.not.mp hz.elementary.ne)
  have hi : (z i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  refine ⟨?_,fun e ↦ hi (congrFun e i),?_⟩
  · change T.map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (z j : ℚ)) = 0
    ext k
    simpa [mulVec,dotProduct] using congrArg (fun v ↦ ((v k : ℤ) : ℚ))
      (mem_null.mp hz.elementary.mem)
  intro x hx sub
  let y : E → ℝ := fun j ↦ (x j : ℝ)
  have mem : y ∈ null T := by
    change realMat T *ᵥ y = 0
    change T.map (Int.castRingHom ℚ) *ᵥ x = 0 at hx
    ext k
    simpa [mulVec,dotProduct,realMat,y] using congrArg (fun v ↦ ((v k : ℚ) : ℝ)) hx
  have sm : support y ⊆ support (realVec z) := by
    intro j hj
    have h' := sub (show j ∈ support x from fun e ↦ hj (by simp [y,e]))
    simpa [Function.mem_support,realVec] using h'
  obtain ⟨a,ha⟩ := hz.elementary.line mem sm
  have eq (j) : (x j : ℝ) = a * (z j : ℝ) := congrFun ha j
  refine ⟨x i / z i,?_⟩
  ext j
  change x j = x i / (z i : ℚ) * (z j : ℚ)
  rw [div_mul_eq_mul_div,eq_div_iff hi]
  have e : (x j : ℝ) * z i = (x i : ℝ) * z j := by rw [eq,eq]; ring
  exact_mod_cast e

end GroupOptimization.GeneralDeltaIP.PortMinor
