import GeneralDeltaIP.ReadingAnchor.Results
import GeneralDeltaIP.ReadingEven.Results
import GeneralDeltaIP.Detection.Results

/-! # One lost binary rank per unbalanced block

Inside every unbalanced set choose a vertex forced to zero by the internal
readings. On the complementary section its potential therefore vanishes.
Arbitrary constant potentials on the blocks instead give even internal
readings, and realize every possible vector of anchor values.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

theorem packBound : PackBound := by
  intro N p C left B dis bad
  choose i mem zero using fun j ↦ anchor C.A (B j) (bad j)
  let F := Matrix.of fun j k ↦ C.R (i j) k
  have eval (z : Fin N → ℤ) (j) : (F *ᵥ z) j = (C.R *ᵥ z) (i j) := rfl
  let S := {e : Fin N | ¬ ∃ j, internal C.A (B j) e}
  rw [← rho_dual]
  refine detect _ S F ?_ ?_
  · intro z hz off
    have eq := (integral_iff C _).mp hz
    rw [Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at eq
    funext j
    rw [eval]
    refine zero j _ fun e he ↦ ?_
    rw [← eq]
    exact off e (fun h ↦ h ⟨j,he⟩)
  intro b
  obtain ⟨x,hx,even⟩ := evenRead _ _ dis b
  refine ⟨C.A *ᵥ x,(integral_iff C _).mpr ?_,?_,?_⟩
  · rw [Chart.proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec x,
      left, one_mulVec, sub_self]
  · intro e he
    obtain ⟨j,h⟩ := not_not.mp he
    exact even j e h
  funext j
  rw [eval, mulVec_mulVec, left, one_mulVec]
  exact hx j _ (mem j)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
