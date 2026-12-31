import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Saturated reduction of rational coordinate spaces

The reduction in fact e001c5d5dcba9a11 uses every integral point of the
rational space. The integer span of a supplied row basis may be too small.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Saturation

variable {ι : Type}

/-- The full lattice of integral points of a rational coordinate space. -/
def integralPoints (L : Submodule ℚ (ι → ℚ)) : Submodule ℤ (ι → ℤ) where
  carrier := {z | (fun i => (z i : ℚ)) ∈ L}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    exact L.zero_mem
  add_mem' := by
    intro x y hx hy
    simpa [Pi.add_def] using L.add_mem hx hy
  smul_mem' := by
    intro a x hx
    simpa [Pi.smul_def] using L.smul_mem (a : ℚ) hx

/-- The binary space of reductions of all integral points of `L`. -/
def modTwo (L : Submodule ℚ (ι → ℚ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {x | ∃ z ∈ integralPoints L, (fun i => (z i : ZMod 2)) = x}
  zero_mem' := ⟨0, (integralPoints L).zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (integralPoints L).add_mem hx hy, by ext; simp⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨b • x, (integralPoints L).smul_mem b hx, by ext; simp⟩

end GroupOptimization.GeneralDeltaIP.Saturation
