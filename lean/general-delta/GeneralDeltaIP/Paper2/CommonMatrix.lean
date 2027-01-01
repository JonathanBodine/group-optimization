import GeneralDeltaIP.Paper2.CommonProjection
import GeneralDeltaIP.Paper2.FlagProgram

/-! # The square relation matrix in the short coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

open Polyhedra
variable {n b : ℕ} {L R : Submodule ℚ (Fin n → ℚ)}
    {W U : Matrix (Fin b) (Fin n) ℤ}

theorem int_kernel (w : ShortFlag.Equations L (L ⊔ R) W)
    {z : Fin n → ℤ} (hz : z ∈ integralPoints (L ⊔ R)) :
    z ∈ integralPoints L ↔ W *ᵥ z = 0 := by
  rw [mem_integralPoints,w.2.1 _ (mem_integralPoints.mp hz)]
  change overQ W *ᵥ intVec ℚ z = 0 ↔ _
  rw [ShortFlag.cast_vec]
  constructor
  · intro h
    ext i
    simpa [intVec] using congrFun h i
  · intro h
    ext i
    simp [h,intVec]

theorem matrix_ker (w : ShortFlag.Equations L (L ⊔ R) W)
    (u : ShortFlag.Extends (L ⊓ R) R U) (y : integralPoints (L ⊔ R)) :
    y ∈ relations L R ↔ ∃ v, (W * Uᵀ) *ᵥ v = W *ᵥ y.val := by
  let z := finBasis ℤ (integralPoints (L ⊓ R))
  obtain ⟨B,hl,hr⟩ := u.2.2 z
  change y.val ∈ integralPoints L ⊔ integralPoints R ↔ _
  constructor
  · rintro hy
    obtain ⟨l,gl,r,gr,e⟩ := Submodule.mem_sup.mp hy
    let a := B.repr ⟨r,gr⟩
    have er : (∑ i, a i • (B i).val) = r := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (integralPoints R).subtype (B.sum_repr ⟨r,gr⟩)
    rw [Fintype.sum_sum_type] at er
    have left (i) : W *ᵥ (B (.inl i)).val = 0 := by
      rw [hl]
      have hi := points_le (inf_le_left : L ⊓ R ≤ L) (z i).property
      exact (int_kernel w (points_le le_sup_left hi)).mp hi
    refine ⟨fun i ↦ a (.inr i),?_⟩
    rw [← e,mulVec_add,(int_kernel w (points_le le_sup_left gl)).mp gl,zero_add,← er,
      mulVec_add,← mulVec_mulVec,mulVec_transpose,vecMul_eq_sum]
    simp only [mulVec_sum,mulVec_smul,left,smul_zero,Finset.sum_const_zero,zero_add,hr]
  · rintro ⟨v,hv⟩
    have hu : Uᵀ *ᵥ v ∈ integralPoints R := by
      rw [mulVec_transpose,vecMul_eq_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [← hr]
      exact (B _).property
    refine Submodule.mem_sup.mpr ⟨_,?_,_,hu,sub_add_cancel y.val _⟩
    rw [int_kernel w ((integralPoints (L ⊔ R)).sub_mem y.property (points_le le_sup_right hu)),
      mulVec_sub,mulVec_mulVec,hv,sub_self]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
