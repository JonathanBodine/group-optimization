import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-- Lemma 2.1 (Distances). Both distances satisfy the triangle inequality, contract
under common linear images (including projections) and sections, are invariant under
duality and are subadditive on coordinate direct sums. The sum type makes the two
ground sets disjoint. -/
theorem distances (U V V' : Submodule K (E → K)) (S : Set E) :
    dist U V' ≤ dist U V + dist V V' ∧ dsym U V' ≤ dsym U V + dsym V V' ∧
    (∀ {X : Type} [Fintype X] (ψ : (E → K) →ₗ[K] (X → K)),
      dist (U.map ψ) (V.map ψ) ≤ dist U V ∧ dsym (U.map ψ) (V.map ψ) ≤ dsym U V) ∧
    dist (proj U S) (proj V S) ≤ dist U V ∧ dsym (proj U S) (proj V S) ≤ dsym U V ∧
    dist (sect U S) (sect V S) ≤ dist U V ∧ dsym (sect U S) (sect V S) ≤ dsym U V ∧
    dist (dual U) (dual V) = dist U V ∧ dsym (dual U) (dual V) = dsym U V ∧
    ∀ {E' : Type} [Fintype E'] (U₁ V₁ : Submodule K (E' → K)),
      dist (directSum U U₁) (directSum V V₁) ≤ dist U V + dist U₁ V₁ ∧
      dsym (directSum U U₁) (directSum V V₁) ≤ dsym U V + dsym U₁ V₁ := by
  refine ⟨Binary.distance_triangle U V V', Binary.codimSum_triangle U V V', ?_,
    Binary.distance_project_le U V S, ?_, Binary.distance_sectionSpace_le U V S, ?_,
    Binary.distance_dual U V, ?_, ?_⟩
  · intro X _ ψ
    exact ⟨Binary.distance_map_le U V ψ,
      Nat.add_le_add (Binary.deficit_map_le U V ψ) (Binary.deficit_map_le V U ψ)⟩
  · let f := read K (Subtype.val : S → E)
    exact Nat.add_le_add (Binary.deficit_map_le U V f) (Binary.deficit_map_le V U f)
  · let W := LinearMap.ker (read K (Subtype.val : ↥(Sᶜ) → E))
    let f := read K (Subtype.val : S → E)
    exact Nat.add_le_add
      ((Binary.deficit_map_le (U ⊓ W) (V ⊓ W) f).trans (Binary.deficit_inf_le U V W))
      ((Binary.deficit_map_le (V ⊓ W) (U ⊓ W) f).trans (Binary.deficit_inf_le V U W))
  · rw [dsym_eq, dsym_eq, dual_eq, dual_eq]
    have := Binary.codimSum_add_twice_finrank_inf U V
    have := Binary.codimSum_add_twice_finrank_inf (Binary.dual U) (Binary.dual V)
    have := Binary.finrank_add_finrank_dual U
    have := Binary.finrank_add_finrank_dual V
    have := Binary.finrank_dual_inf_dual U V
    omega
  · intro E' _ U₁ V₁
    refine ⟨Binary.distance_directSum_le U V U₁ V₁, ?_⟩
    simp only [dsym_eq, directSum_eq]
    have hi : Binary.directSum U U₁ ⊓ Binary.directSum V V₁ =
        Binary.directSum (U ⊓ V) (U₁ ⊓ V₁) := by
      ext x
      simp only [Submodule.mem_inf, Binary.mem_directSum]
      tauto
    have h := Binary.codimSum_add_twice_finrank_inf (Binary.directSum U U₁)
      (Binary.directSum V V₁)
    rw [hi, Binary.finrank_directSum, Binary.finrank_directSum, Binary.finrank_directSum] at h
    have := Binary.codimSum_add_twice_finrank_inf U V
    have := Binary.codimSum_add_twice_finrank_inf U₁ V₁
    omega

end GroupOptimization.DeltaModularIP
end
