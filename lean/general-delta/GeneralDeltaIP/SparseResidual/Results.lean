import GeneralDeltaIP.SparseResidual.Minimum
import GeneralDeltaIP.ResidualDual.Results
import GeneralDeltaIP.WordVertex.Results
import GeneralDeltaIP.Regularity.Closure

/-!
# An integral residual supported on few columns

Use the dual TU row space to describe the coset of the price row.
Absolute-value minimization there gives an integral vector, even
when the original set of equation rows is dependent.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Cap Finset

private theorem rational_cast {N t : ℕ} (A : Matrix (Fin t) (Fin N) ℤ)
    (q : Fin N → ℚ) :
    realMatrix A *ᵥ (fun i ↦ (q i : ℝ)) = (fun j ↦ ((overQ A *ᵥ q) j : ℝ)) := by
  ext j
  simp [realMatrix,overQ,mulVec,dotProduct]

theorem sparseResidual : SparseResidual := by
  intro N h T tu c K small
  obtain ⟨p,bound⟩ := residual_dual c K small
  obtain ⟨t,A,_,ha,uta,_⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (atMost_dual_iff.mpr (Binary.tu_lift tu).1)
  have dual (q : Fin N → ℚ) : q ∈ rowSpace T ↔ overQ A *ᵥ q = 0 := by
    have eq : rowSpace T = Binary.dual (rowSpace A) := by rw [ha.2,Binary.dual_dual]
    rw [eq,dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
    rfl
  have mem : p ᵥ* overQ T ∈ rowSpace T := by
    rw [rowSpace_eq_range]
    exact ⟨p,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  let q := (fun i ↦ (c i : ℚ)) - p ᵥ* overQ T
  have image : overQ A *ᵥ q = (fun j ↦ ((A *ᵥ c) j : ℚ)) := by
    unfold q
    rw [mulVec_sub,(dual _).mp mem,sub_zero]
    exact funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec A c j).symm
  have cast : realMatrix A *ᵥ (fun i ↦ (q i : ℝ)) = (fun j ↦ ((A *ᵥ c) j : ℝ)) := by
    rw [rational_cast,image]
    simp
  obtain ⟨y,he,_,cost,den⟩ := absolute_preimage (MaxMinors.of_tu uta ha.1)
    _ (fun _ ↦ 1) (A *ᵥ c) (fun _ ↦ zero_le_one) cast
  simp only [Nat.factorial_one,Nat.cast_one,one_mul] at den cost
  choose z hz using den
  refine ⟨z,support_card z ?_,(dual _).mpr ?_⟩
  · have s : (∑ i, |q i|) ≤ (K : ℚ) := bound
    simp_rw [← hz]
    exact cost.trans (by exact_mod_cast s)
  · have eq : A *ᵥ z = A *ᵥ c := by
      funext i
      apply Int.cast_injective (α := ℝ)
      refine ((Int.castRingHom ℝ).map_mulVec A z i).trans ?_
      exact (congrFun (congrArg (realMatrix A *ᵥ ·) (funext hz).symm) i).trans (congrFun he i)
    change overQ A *ᵥ (fun i ↦ ((c - z) i : ℚ)) = 0
    have castDiff : overQ A *ᵥ (fun i ↦ ((c - z) i : ℚ)) =
        (fun j ↦ ((A *ᵥ (c-z)) j : ℚ)) :=
      funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec A (c-z) j).symm
    rw [castDiff,mulVec_sub,eq,sub_self]
    ext
    simp

end GroupOptimization.GeneralDeltaIP.Gain
