import GeneralDeltaChallenges.FlowEqualitySkew
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Codimension losses for bilinear tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {K I J E H : Type} [Field K] [Fintype I] [Fintype J] [Fintype E] [Fintype H]

private theorem complement (D : Matrix E I K) :
    ∃ P : Matrix I I K, P.rank ≤ Fintype.card E ∧ D * (1 - P) = 0 := by
  let S := LinearMap.ker D.mulVecLin
  obtain ⟨Q,hQ⟩ := S.exists_isCompl
  let p := Q.projection S hQ.symm
  have hp : LinearMap.ker p = S := Submodule.ker_projection hQ.symm
  refine ⟨p.toMatrix',?_,?_⟩
  · have eq := p.finrank_range_add_finrank_ker
    rw [hp] at eq
    have eq' := D.mulVecLin.finrank_range_add_finrank_ker
    change Module.finrank K (LinearMap.range (Matrix.toLin' p.toMatrix')) ≤ _
    rw [Matrix.toLin'_toMatrix']
    have h : Module.finrank K (LinearMap.range p) = D.rank :=
      Nat.add_right_cancel (eq.trans eq'.symm)
    rw [h]
    exact rank_le_card_height D
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,map_sub,Matrix.toLin'_toMatrix',map_zero]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,Matrix.toLin'_one,
      LinearMap.id_apply,LinearMap.zero_apply]
    change x - p x ∈ S
    have eq : x - p x = S.projection Q hQ x :=
      sub_eq_iff_eq_add.mpr (Submodule.projection_add_projection_eq_self hQ x).symm
    rw [eq]
    exact Submodule.projection_apply_mem _ _

omit [Fintype I] in
theorem rank_add (A B : Matrix I J K) : (A+B).rank ≤ A.rank + B.rank := by
  have inc : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,add_mulVec]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  exact (Submodule.finrank_mono inc).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

omit [Fintype I] in
theorem rank_scale (A : Matrix I J K) (c : K) : (c • A).rank ≤ A.rank := by
  have inc : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact ⟨c • x,by simp⟩
  exact Submodule.finrank_mono inc

omit [Fintype I] in
theorem rank_diff (A B : Matrix I J K) : (A-B).rank ≤ A.rank + B.rank := by
  simpa [sub_eq_add_neg] using
    (rank_add A ((-1:K) • B)).trans (Nat.add_le_add_left (rank_scale B (-1)) _)

theorem rank_restrict (A : Matrix I J K) (D : Matrix E I K) (B : Matrix H J K)
    (zero : ∀ x y, D *ᵥ x = 0 → B *ᵥ y = 0 → x ⬝ᵥ A *ᵥ y = 0) :
    A.rank ≤ Fintype.card E + Fintype.card H := by
  obtain ⟨P,hP,left⟩ := complement D
  obtain ⟨Q,hQ,right⟩ := complement B
  have van : (1-P)ᵀ * (A * (1-Q)) = 0 := by
    ext i j
    exact zero ((1-P).col i) ((1-Q).col j)
      (congrArg (fun T ↦ T.col i) left) (congrArg (fun T ↦ T.col j) right)
  rw [transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at van
  have eq : A = Pᵀ * (A * (1-Q)) + A*Q := by
    rw [← van,Matrix.mul_sub,Matrix.mul_one,sub_add_cancel]
  calc
    _ = _ := congrArg Matrix.rank eq
    _ ≤ _ := (rank_add _ _).trans (Nat.add_le_add
      ((rank_mul_le_left _ _).trans ((rank_transpose _).le.trans hP))
      ((rank_mul_le_right _ _).trans hQ))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
