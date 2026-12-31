import GeneralDeltaIP.Nested.Extension
import GeneralDeltaIP.Nested.Primitive

/-! # The cap on an arbitrary indexing of a lattice basis -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection

open Matrix Module Saturation Cap

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
  {L : Submodule ℚ (ι → ℚ)} (b : Basis J ℤ (integralPoints L))

private theorem normalized_reindex (I : J → ι) :
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs =
      normalized (rows (b.reindex (Fintype.equivFin J))) (I ∘ (Fintype.equivFin J).symm) := by
  rw [normalized, primitive_rows, Nat.div_one, magnitude,
    ← det_submatrix_equiv_self (Fintype.equivFin J).symm]
  congr 2
  ext i j
  simp [rows, Basis.reindex_apply]

theorem maximal_bound (I : J → ι) :
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs ≤ rho L := by
  rw [normalized_reindex]
  exact (presents_rows _).atMost_iff.mp (rho_le_iff.mp le_rfl) _

theorem attains : ∃ I : J → ι,
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs = rho L := by
  have h := rho_mem_spectrum L
  rw [(presents_rows (b.reindex (Fintype.equivFin J))).spectrum_eq] at h
  obtain ⟨_, I, hI⟩ := h
  refine ⟨I ∘ Fintype.equivFin J, ?_⟩
  rw [normalized_reindex, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact hI

theorem nested : Nested :=
  ⟨fun h b => extend h b, fun b => ⟨maximal_bound b, attains b⟩⟩

end GroupOptimization.GeneralDeltaIP.Intersection
