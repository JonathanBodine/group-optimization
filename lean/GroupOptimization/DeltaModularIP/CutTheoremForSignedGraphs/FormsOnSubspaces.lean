import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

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

/-- Lemma I.12 (Forms on subspaces). Restriction costs at most the sum of
the two codimensions in rank, in particular when the restriction vanishes. -/
theorem formsOnSubspaces [Field K] [Fintype I] [Fintype J] (M : Matrix I J K)
    (Y₁ : Submodule K (I → K)) (Y₂ : Submodule K (J → K)) (t₁ t₂ : ℕ)
    (h₁ : finrank K ((I → K) ⧸ Y₁) ≤ t₁) (h₂ : finrank K ((J → K) ⧸ Y₂) ≤ t₂) :
    M.rank ≤ t₁ + t₂ + restrictedRank M Y₁ Y₂ ∧
      ((∀ a ∈ Y₁, ∀ b ∈ Y₂, a ⬝ᵥ M *ᵥ b = 0) → M.rank ≤ t₁ + t₂) := by
  let F : (I → K) →ₗ[K] (J → K) →ₗ[K] K := Matrix.toLinearMap₂' K M
  let L := F.compl₁₂ Y₁.subtype Y₂.subtype
  let U := LinearMap.ker L
  let g := Mᵀ.mulVecLin.comp (Y₁.subtype.comp U.subtype)
  let h := F.comp (Y₁.subtype.comp U.subtype)
  have ker : LinearMap.ker g = LinearMap.ker h := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff]
    simp only [g, h, F, LinearMap.comp_apply, mulVecLin_apply, Matrix.toLinearMap₂'_apply',
      LinearMap.zero_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    exact dotProduct_eq_zero_iff.symm
  have bound : LinearMap.range h ≤ Y₂.dualAnnihilator := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun y hy ↦ DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) ⟨y, hy⟩
  have incl : (LinearMap.ker g).map (Y₁.subtype.comp U.subtype) ≤
      LinearMap.ker Mᵀ.mulVecLin := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have loss := Submodule.finrank_mono incl
  rw [← (Submodule.equivMapOfInjective (Y₁.subtype.comp U.subtype)
    (Y₁.injective_subtype.comp U.injective_subtype) _).finrank_eq, ker] at loss
  have est : M.rank ≤ t₁ + t₂ + restrictedRank M Y₁ Y₂ := by
    rw [← rank_transpose]
    change finrank K (LinearMap.range Mᵀ.mulVecLin) ≤ _ + finrank K (LinearMap.range L)
    have e := L.finrank_range_add_finrank_ker
    change _ + finrank K U = _ at e
    have := Mᵀ.mulVecLin.finrank_range_add_finrank_ker
    have e₁ := Y₁.finrank_quotient_add_finrank
    have e₂ := Y₂.finrank_quotient_add_finrank
    have e₃ := Subspace.finrank_add_finrank_dualAnnihilator_eq Y₂
    have e₄ := Submodule.finrank_mono bound
    have e₅ := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥U) (V₂ := Module.Dual K (J → K)) h
    have hdim : finrank K (LinearMap.range h) + finrank K Y₂ ≤ finrank K (J → K) :=
      (Nat.add_le_add_right e₄ _).trans (by rw [Nat.add_comm]; exact e₃.le)
    have hsum := (Nat.add_le_add_right hdim (finrank K (LinearMap.ker h)))
    rw [Nat.add_right_comm, show finrank K (LinearMap.range h) + finrank K (LinearMap.ker h) =
      finrank K U from e₅] at hsum
    omega
  refine ⟨est, fun hz ↦ ?_⟩
  have zero : L = 0 := by
    ext a b
    change F a.val b.val = 0
    rw [show F = Matrix.toLinearMap₂' K M from rfl, Matrix.toLinearMap₂'_apply']
    exact hz _ a.property _ b.property
  change M.rank ≤ t₁ + t₂ + finrank K (LinearMap.range L) at est
  rw [zero, LinearMap.range_zero, finrank_bot, add_zero] at est
  exact est

end GroupOptimization.DeltaModularIP.Cut
end
