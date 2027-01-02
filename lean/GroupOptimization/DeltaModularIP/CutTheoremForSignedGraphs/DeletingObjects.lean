import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DeletingObjectsHelpers
import GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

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

/-- Lemma I.9 (Deleting objects). The inverse specializes regularly to the
smaller inverse on surviving nodes with zero cross entries. Its leaf block
and the surviving columns of its leaf rows acquire exactly the stated zero padding. -/
theorem deletingObjects [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (O : Set (Object E R)) (χ : AddChar G ℂ) :
    let M := H.incidentTransitions O
    let U := (H.T χ)⁻¹
    let U' := (H.TAfter χ O)⁻¹
    (∀ x y, RegularAt M (U x y)) ∧
    (∀ x y : Remaining O, ζ M (U x.val y.val) = U' x y) ∧
    (∀ x : Remaining O, ∀ y : Node E R, y.1 ∈ O →
      ζ M (U x.val y) = 0 ∧ ζ M (U y x.val) = 0) ∧
    (∀ f g, ζ M (H.Ψ χ f g) =
      if hf : Sum.inr f ∉ O then
        if hg : Sum.inr g ∉ O then H.ΨAfter χ O ⟨f, hf⟩ ⟨g, hg⟩ else 0
      else 0) ∧
    (∀ f (y : Remaining O), ζ M (U (leaf f) y.val) =
      if hf : Sum.inr f ∉ O then U' (keptLeaf O ⟨f, hf⟩) y else 0) := by
  let B := deletingObjects_aux_B H χ O
  have unit := deletingObjects_aux_unit H χ O
  have spec (x y : Node E R) : RegularAt (H.incidentTransitions O) ((H.T χ)⁻¹ x y) ∧
      ζ (H.incidentTransitions O) ((H.T χ)⁻¹ x y) = B⁻¹ x y :=
    rationalFunctions_aux_rel_spec (deletingObjects_aux_inverse
      (deletingObjects_aux_entries H χ O) unit.ne_zero x y)
  have skew : (B⁻¹)ᵀ = -B⁻¹ := Equality.skew_inverse B (by
    ext x y
    exact deletingObjects_aux_symm H χ O x y) unit
  have vanish (x y : Node E R) (hx : x.1 ∈ O) (hy : mate x ≠ y) : B⁻¹ x y = 0 := by
    have eq := congrArg (fun A ↦ A (mate x) y) (Matrix.mul_nonsing_inv B unit)
    change (B * B⁻¹) (mate x) y = (1 : Matrix _ _ H.𝔽) _ _ at eq
    rw [Matrix.mul_apply,Finset.sum_eq_single x,Matrix.one_apply,ite_eq_right hy] at eq
    · have nz := deletingObjects_aux_base H χ O (mate x)
      rw [walkDigraph_aux_mate] at nz
      exact (mul_eq_zero.mp eq).resolve_left nz
    · intro z _ hz
      simp [B,deletingObjects_aux_B,walkDigraph_aux_mate,hz,show (mate x).1 ∈ O from hx]
    · simp
  have zero (x : Remaining O) (y : Node E R) (hy : y.1 ∈ O) :
      B⁻¹ x.val y = 0 ∧ B⁻¹ y x.val = 0 := by
    have z := vanish y x.val hy fun e ↦ x.property (e ▸ (show (mate y).1 ∈ O from hy))
    exact ⟨(show B⁻¹ x.val y = -B⁻¹ y x.val from congrArg (fun A ↦ A y x.val) skew).trans
      (by rw [z,neg_zero]),z⟩
  have keep := deletingObjects_aux_keep H χ O
  refine ⟨fun x y ↦ (spec x y).1, fun x y ↦ (spec _ _).2.trans (keep x y),?_,?_,?_⟩
  · intro x y hy
    rw [(spec _ _).2,(spec _ _).2]
    exact zero x y hy
  · intro f g
    rw [Ψ,Matrix.submatrix_apply,(spec _ _).2]
    split
    · rename_i hf
      split
      · rename_i hg
        exact keep (keptLeaf O ⟨f,hf⟩) (keptLeaf O ⟨g,hg⟩)
      · rename_i hg
        exact (zero (keptLeaf O ⟨f,hf⟩) (leaf g) (not_not.mp hg)).1
    · rename_i hf
      exact vanish _ _ (not_not.mp hf) (by simp [mate,leaf])
  · intro f y
    rw [(spec _ _).2]
    split
    · rename_i hf
      exact keep (keptLeaf O ⟨f,hf⟩) y
    · rename_i hf
      exact (zero y (leaf f) (not_not.mp hf)).2

end GroupOptimization.DeltaModularIP.Cut
end
