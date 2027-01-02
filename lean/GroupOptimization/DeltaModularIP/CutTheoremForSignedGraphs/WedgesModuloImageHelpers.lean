import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DifferenceOfBoundedRankHelpers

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
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

theorem variationIdentity_aux_kills [Fintype I] [Field K] {M : Matrix I I K}
    (sk : Mᵀ = -M) {u : I → K} (hu : M *ᵥ u = 0) :
    Equality.Kills (Equality.space M) u := by
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,sk,
    neg_mulVec,hu,neg_zero,zero_dotProduct]

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)

theorem variationIdentity_aux_over [Field K] [Algebra H.𝔽 K] :
    (overField K (H.Y ψ ω))ᵀ = -overField K (H.Y ψ ω) := by
  change overField K ((H.Y ψ ω)ᵀ) = _
  rw [variationIdentity_aux_skew,overField,Matrix.map_neg _ (map_neg _)]
  rfl

theorem variationIdentity_aux_derive [Field K] [Algebra ℂ K] [Algebra H.𝔽 K]
    [IsScalarTower ℂ H.𝔽 K] (d : H.Variation ψ K) :
    let P := overField K H.P
    let Q := overField K (H.Q ψ ω)
    (overField K (H.Y ψ ω)).map d.D =
      wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂) - wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂') := by
  let U := overField K (H.T 1)⁻¹
  let W := overField K (H.T ψ)⁻¹
  let s := fun f ↦ algebraMap ℂ K (if f ∈ H.A then ↑ω else (↑ω⁻¹ : ℂ))
  have resp (χ : AddChar G ℂ) (x y : Node E R → K)
      (h : (overField K (H.T χ)).map d.D = wedge x y) :=
    variationIdentity_aux_inverse (H.T χ) (characterSumsOfPfaffians_aux_inverse H χ).1
      (characterSumsOfPfaffians_aux_inverse H χ).2 d.D x y h
  have dU : U.map d.D = wedge (U *ᵥ d.a₁) (U *ᵥ d.a₂) := resp _ _ _ d.trivial
  have dW : W.map d.D = wedge (W *ᵥ d.a₁') (W *ᵥ d.a₂') := resp _ _ _ d.twisted
  have ds (f) : d.D (s f) = 0 := by simp [s]
  have qx (v : Node E R → K) (i : R) :
      (overField K (H.Q ψ ω) *ᵥ v) i = s i * (W *ᵥ v) (leaf i) := by
    simp only [overField,Q,S,mulVec,dotProduct,Matrix.map_apply,diagonal_mul,submatrix_apply,
      id_eq,map_mul,← IsScalarTower.algebraMap_apply ℂ H.𝔽 K,W,s,Finset.mul_sum,mul_assoc]
  have px (v : Node E R → K) (i : R) :
      (overField K H.P *ᵥ v) i = (U *ᵥ v) (leaf i) := rfl
  have entry (i j) : overField K (H.Y ψ ω) i j =
      U (leaf i) (leaf j) - s i * W (leaf i) (leaf j) * s j := by
    simp only [overField,Y,S,Ψ,Matrix.map_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,
      submatrix_apply,map_mul,map_sub,← IsScalarTower.algebraMap_apply ℂ H.𝔽 K,U,W,s]
  ext i j
  have du := congrArg (fun A ↦ A (leaf i) (leaf j)) dU
  have dw := congrArg (fun A ↦ A (leaf i) (leaf j)) dW
  simp only [Matrix.map_apply,wedge,Matrix.sub_apply,vecMulVec_apply] at du dw
  simp only [Matrix.map_apply,entry,map_sub,Derivation.leibniz,ds,du,dw,wedge,Matrix.sub_apply,
    vecMulVec_apply,qx,px,smul_eq_mul]
  ring

end

section

variable [Field K] [Fintype I]

omit [Fintype I] in
theorem wedgesModuloImage_aux_ind (W : Submodule K (I → K)) (x y : I → K)
    (h : LinearIndependent K ![W.mkQ x,W.mkQ y]) : Equality.Independent W x y := by
  intro a b m
  apply LinearIndependent.pair_iff.mp h
  rw [← map_smul, ← map_smul, ← map_add]
  exact (Submodule.Quotient.mk_eq_zero W).mpr m

end
end GroupOptimization.DeltaModularIP.Cut
end
