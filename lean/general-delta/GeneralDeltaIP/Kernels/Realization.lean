import GeneralDeltaChallenges.Kernels
import GeneralDeltaIP.Kernels.Primitive
import GeneralDeltaIP.Lattice.Equations

/-! # Realizing a capped space by a promised inequality matrix

Use the transpose of a primitive presentation of the perpendicular. The
right-hand side and objective can both be zero. Only the matrix matters
for the rank and minor promises and the kernel.
-/

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary Replication

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)} {D : ℕ}

/-- Realize the entire space, up to the choice of numbering of its labels.
The matrix is primitive even when the allowed determinant bound is large. -/
theorem AtMost.exists_kernel (h : AtMost L D) :
    ∃ I : Instance, I.Promised D ∧ content I.Aᵀ = 1 ∧
      ∃ e : Fin I.m ≃ ι, I.kernel = copies L e := by
  let e := (Fintype.equivFin ι).symm
  have hm := (atMost_copies_iff e.surjective).mpr h
  obtain ⟨A,hA,hc,hbound⟩ := (atMost_dual_iff.mpr hm).exists_primitive
  let I : Instance := ⟨_,_,Aᵀ,0,0⟩
  refine ⟨I,⟨hA.rank_transpose,fun J ↦ ?_⟩,?_,e,?_⟩
  · change (Aᵀ.submatrix J id).det.natAbs ≤ D
    rw [← Lattice.magnitude_transpose,transpose_transpose]
    exact hbound J
  · change content Aᵀᵀ = 1
    rwa [transpose_transpose]
  · change Lattice.equations Aᵀ = copies L e
    rw [Lattice.equations_eq_dual,transpose_transpose,hA.2,dual_dual]

/-- Both numerical invariants are unchanged by the realization. -/
theorem AtMost.exists_kernel_invariants (h : AtMost L D) :
    ∃ I : Instance, I.Promised D ∧ content I.Aᵀ = 1 ∧
      rho I.kernel = rho L ∧ d₂ I.kernel = d₂ L := by
  obtain ⟨I,hI,hc,e,he⟩ := h.exists_kernel
  refine ⟨I,hI,hc,?_,?_⟩
  · rw [he,rho_copies e.surjective]
  · rw [he,d₂_copies e.surjective]

end GroupOptimization.GeneralDeltaIP.Cap
