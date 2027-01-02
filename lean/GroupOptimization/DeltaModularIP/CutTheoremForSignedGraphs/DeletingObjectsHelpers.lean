import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MatchingsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

theorem deletingObjects_aux_keep [AddCommGroup G] [Fintype E] [Fintype R]
    (H : PortGraph V E R G) (χ : AddChar G ℂ) (O : Set (Object E R))
    (x y : Remaining O) :
    (deletingObjects_aux_B H χ O)⁻¹ x.val y.val = (H.TAfter χ O)⁻¹ x y := by
  let B := deletingObjects_aux_B H χ O
  have eq : (H.TAfter χ O)⁻¹ =
      B⁻¹.submatrix (Subtype.val : Remaining O → _) Subtype.val := by
    apply Matrix.inv_eq_right_inv
    ext i j
    let a := fun z ↦ B i.val z * B⁻¹ z j.val
    have h := congrArg (fun A ↦ A i.val j.val)
      (Matrix.mul_nonsing_inv B (deletingObjects_aux_unit H χ O))
    change (B * B⁻¹) i.val j.val = (1 : Matrix _ _ H.𝔽) i.val j.val at h
    rw [Matrix.mul_apply] at h
    have sub : ∑ z : Remaining O, a z.val = ∑ z, a z := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun z : Node E R ↦ z.1 ∉ O))
        (by simp) a]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have n : z.1 ∈ O := by simpa using hn
      have ne : z ≠ mate i.val := fun e ↦ i.property (by rw [e] at n; exact n)
      simp [a,B,deletingObjects_aux_B,n,ne]
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (sub.trans (h.trans ?_))
    · apply Finset.sum_congr rfl
      intro z _
      simp [a,TAfter,B,deletingObjects_aux_B,i.property,z.property]
    · simp [Matrix.one_apply,Subtype.val_inj]
  rw [eq]
  rfl

end GroupOptimization.DeltaModularIP.Cut
end
