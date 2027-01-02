import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LipschitzBound
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReductionAndDuality
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SharpLayerBoundHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

private theorem sharpDistanceWitness_aux_normalize (M : sharpLayerBound_aux_Matrix)
    (J : Fin 7 → Fin 14) (h : magnitude M J = 1) (bound : ∀ K, magnitude M K ≤ 1) :
    ∃ T : sharpLayerBound_aux_Matrix, M.submatrix id J * T = M ∧ TU T ∧ row₂ M ≤ row₂ T := by
  let P := M.submatrix id J
  have unit : IsUnit P.det := Int.isUnit_iff_natAbs_eq.mpr h
  let T := P⁻¹ * M
  have eq : P * T = M := by
    rw [show T = P⁻¹ * M from rfl, ← Matrix.mul_assoc, mul_nonsing_inv _ unit, Matrix.one_mul]
  have base : T.submatrix id J = 1 := by
    rw [show T = P⁻¹ * M from rfl, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul _ unit
  refine ⟨T, eq, Saturation.isTotallyUnimodular_of_identity base ?_, ?_⟩
  · intro K
    have b := bound K
    rw [magnitude, ← eq, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
      det_mul, Int.natAbs_mul, Int.natAbs_of_isUnit unit, one_mul] at b
    have disj : (T.submatrix id K).det = 0 ∨ (T.submatrix id K).det = 1 ∨
        (T.submatrix id K).det = -1 := by omega
    rcases disj with z|z|z
    · exact ⟨0,z.symm⟩
    · exact ⟨1,z.symm⟩
    · exact ⟨-1,by simpa using z.symm⟩
  · rw [← eq, row₂, Matrix.map_mul, row₂]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← range_vecMulLinear]
    exact ⟨(P.map (Int.castRingHom (ZMod 2))).row i,rfl⟩

private theorem sharpDistanceWitness_aux_close (T : sharpLayerBound_aux_Matrix) (tu : TU T)
    (shared : ∀ i : Fin 7, i ≠ 3 → sharpLayerBound_aux_rows.row i ∈
      row₂ T ⊓ bin (row witnessMatrix)) : dreg (bin (row witnessMatrix)) ≤ 1 := by
  have six := (Saturation.binary_independent_of_odd_content sharpLayerBound_aux_odd).comp
    (Fin.succAbove (3 : Fin 7)) Fin.succAbove_right_injective
  have sub : Submodule.span (ZMod 2) (Set.range (sharpLayerBound_aux_rows.row ∘
      Fin.succAbove (3 : Fin 7))) ≤ row₂ T ⊓ bin (row witnessMatrix) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact shared _ (Fin.succAbove_ne _ i)
  have low := Submodule.finrank_mono sub
  unfold sharpLayerBound_aux_rows at low
  rw [finrank_span_eq_card six, Fintype.card_fin] at low
  have high : finrank (ZMod 2) (row₂ T) ≤ 7 := by
    rw [row₂, ← range_vecMulLinear]
    exact (LinearMap.finrank_range_le _).trans_eq (by rw [finrank_pi, Fintype.card_fin])
  rw [dreg_eq, Binary.regularDistance_le_iff]
  refine ⟨row₂ T, ⟨7,T,tu,rfl⟩, ?_⟩
  rw [Binary.distance_comm, Binary.distance, (reductionAndDuality _).2.1, sharpLayerBound_aux_pres.dim]
  omega

/-- Remark 5.7. Replacing row four leaves 448 nonzero unimodular maximal minors.
Normalization on a unimodular basis gives a TU comparison sharing the other six rows.
The example attains twice its distance to regularity in layers. -/
theorem sharpDistanceWitness :
    witnessBases.card = 3432 ∧ (∀ J ∈ witnessBases, magnitude replacedMatrix J ≤ 1) ∧
    (witnessBases.filter fun J ↦ magnitude replacedMatrix J ≠ 0).card = 448 ∧
    (∃ (J : Fin 7 → Fin 14) (T : Matrix (Fin 7) (Fin 14) ℤ),
      magnitude replacedMatrix J = 1 ∧ replacedMatrix.submatrix id J * T = replacedMatrix ∧
      TU T ∧ ∀ i : Fin 7, i ≠ 3 →
        (witnessMatrix.map (Int.castRingHom (ZMod 2))).row i ∈ row₂ T ⊓ bin (row witnessMatrix)) ∧
    dreg (bin (row witnessMatrix)) = 1 ∧ layers (bin (row witnessMatrix)) = 2 := by
  have b : ∀ J ∈ witnessBases, magnitude replacedMatrix J ≤ 1 :=
    fun J h ↦ (sharpLayerBound_aux_tested J h).2
  obtain ⟨T,ht,tu,sub⟩ := sharpDistanceWitness_aux_normalize _ _
    sharpDistanceWitness_aux_unimod (sharpLayerBound_aux_bound _ _ b)
  have shared (i : Fin 7) (hi : i ≠ 3) : sharpLayerBound_aux_rows.row i ∈
      row₂ T ⊓ bin (row witnessMatrix) := by
    rw [sharpLayerBound_aux_bin]
    refine ⟨sub (Submodule.subset_span ⟨i,?_⟩),Submodule.subset_span ⟨i,rfl⟩⟩
    funext j
    simp [replacedMatrix,sharpLayerBound_aux_rows,Matrix.updateRow_ne hi]
  have upper := sharpDistanceWitness_aux_close T tu shared
  have lower := sharpLayerBound_aux_layers
  have lip := (lipschitzBound (bin (row witnessMatrix)) (bin (row witnessMatrix))).2.2.1
  exact ⟨sharpLayerBound_aux_card,b,sharpDistanceWitness_aux_count,
    ⟨_,T,sharpDistanceWitness_aux_unimod,ht,tu,shared⟩,by omega,by omega⟩

end GroupOptimization.DeltaModularIP
end
