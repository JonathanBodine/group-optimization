import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.OrderOfElement

/-! # A power of two from successive lattice extensions -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Submodule

/-- Adjoining the vectors one by one costs an even relative index at each
step. The test at step `j` only needs to vanish on the part of the original
lattice in `U j`, provided this subspace contains the prefix through `j`. -/
theorem pow_two_dvd_index {E : Type} [AddCommGroup E] {k : ℕ}
    (P : Submodule ℤ E) (v : Fin k → E) (U : Fin k → Submodule ℤ E)
    (f : Fin k → E →ₗ[ℤ] ZMod 2) (hv : ∀ i j, i ≤ j → v i ∈ U j)
    (hp : ∀ j u, u ∈ P → u ∈ U j → f j u = 0)
    (hu : ∀ i j, i < j → f j (v i) = 0) (hd : ∀ j, f j (v j) ≠ 0) :
    2 ^ k ∣ P.toAddSubgroup.index := by
  let B := fun n : ℕ => span ℤ (v '' {i | i.val < n})
  let H := fun n => (P ⊔ B n).toAddSubgroup
  have hstep (j : Fin k) : 2 * (H (j.val + 1)).index ∣ (H j.val).index := by
    have hb : B j.val ≤ B (j.val + 1) :=
      span_mono (Set.image_mono (fun _ hi => Nat.lt_succ_of_lt hi))
    have hle : H j.val ≤ H (j.val + 1) := sup_le_sup_left hb P
    have hm : v j ∈ H (j.val + 1) :=
      mem_sup_right (subset_span ⟨j, Nat.lt_succ_self j.val, rfl⟩)
    let d := (H j.val).relIndex (H (j.val + 1))
    have hmem : d • v j ∈ P ⊔ B j.val := (H j.val).nsmul_relIndex_mem hm
    obtain ⟨a, ha, b, hb', he⟩ := mem_sup.mp hmem
    have hB : B j.val ≤ U j ⊓ LinearMap.ker (f j) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hv i j (le_of_lt (show i < j from hi)), hu i j hi⟩
    have ha' : a ∈ U j := by
      rw [eq_sub_of_add_eq he]
      exact (U j).sub_mem ((U j).nsmul_mem (hv j j le_rfl) _) (hB hb').1
    have heven : 2 ∣ d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hz := congrArg (f j) he
      rw [map_add, hp j a ha ha', LinearMap.mem_ker.mp (hB hb').2, zero_add,
        map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_right (hd j)
    rw [← AddSubgroup.relIndex_mul_index hle]
    exact mul_dvd_mul_right heven _
  have hdiv (n : ℕ) (hn : n ≤ k) : 2 ^ n * (H n).index ∣ P.toAddSubgroup.index := by
    induction n with
    | zero =>
      have hz : B 0 = ⊥ := by simp [B]
      simp [H, hz]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_dvd_mul_left _ (hstep ⟨n, hn⟩)).trans (ih (by omega))
  exact (dvd_mul_right _ _).trans (hdiv k le_rfl)

/-- The index of the column lattice of a nonsingular integer matrix. -/
theorem index_span_cols {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    (span ℤ (Set.range A.col)).toAddSubgroup.index = A.det.natAbs := by
  let b := Module.Basis.span (Matrix.linearIndependent_cols_of_det_ne_zero hA)
  change Nat.card ((ι → ℤ) ⧸ span ℤ (Set.range A.col)) = _
  rw [← natAbs_det_basis_change (Pi.basisFun ℤ ι) _ b, Module.Basis.det_apply]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, b]

end GroupOptimization.GeneralDeltaIP.Triangular
