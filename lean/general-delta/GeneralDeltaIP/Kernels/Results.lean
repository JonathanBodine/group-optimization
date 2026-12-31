import GeneralDeltaIP.Kernels.Realization
import GeneralDeltaIP.Reduction.Structural

/-! # Identical distance thresholds for spaces and instance kernels

The equivalence concerns the structural hypothesis only. No program for
searching for a comparison is needed in either direction.
-/

namespace GroupOptimization.GeneralDeltaIP

theorem kernelEquivalence : KernelEquivalence := by
  intro D a
  constructor
  · exact fun h I hI ↦ h I.kernel (hI.kernel I)
  · intro h ι _ L hL
    obtain ⟨I,hI,_,_,hd⟩ := hL.exists_kernel_invariants
    exact hd.symm.trans_le (h I hI)

theorem boundedDistanceAt_iff_kernels (D : ℕ) :
    BoundedDistanceAt D ↔ ∃ a : ℕ, ∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a :=
  exists_congr (kernelEquivalence D)

end GroupOptimization.GeneralDeltaIP
