import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.3), lifting a cut in Lemma B.10. The lifted cut has no
larger order. In the equality case both inclusions of spans from the
assignment are equalities, expressed by equality of the respective ranks.
Zero pins in the padded center contribute nothing to r_C(Z) or r_C(Zᶜ). -/
theorem liftCut [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (J R : Set E) (X : Set R) (Z : Set E) (h : Assignment V p J R X Z) :
    let C₀ := cleared V J
    let K := proj C₀ R
    conn V Z = r C₀ Z + r C₀ Zᶜ - finrank (ZMod 2) C₀ ∧
    r C₀ Z + r C₀ Zᶜ - finrank (ZMod 2) C₀ ≤ r K X + r K Xᶜ - r K Set.univ ∧
    r K X + r K Xᶜ - r K Set.univ = conn K X ∧
    (conn V Z = conn K X → r C₀ Z = r K X ∧ r C₀ Zᶜ = r K Xᶜ) := by
  intro C₀ K
  have same : conn V Z = conn C₀ Z := by
    rw [conn_eq, conn_eq]
    exact (Block.clear_eq V p J Z h.bases h.whole).2.symm
  have full := rank_univ K
  have size : finrank (ZMod 2) K = finrank (ZMod 2) C₀ :=
    (asSimplification h.simplify).rank
  have left : r C₀ Z ≤ r K X := Block.Determines.rank (U := C₀) (A := X) (X := Z) h.left
  have right : r C₀ Zᶜ ≤ r K Xᶜ :=
    Block.Determines.rank (U := C₀) (A := Xᶜ) (X := Zᶜ) h.right
  have sum (W : BinarySpace R) : conn W X + finrank (ZMod 2) W = r W X + r W Xᶜ := by
    rw [conn_eq]
    exact Binary.cutOrder_add_finrank W X
  have a : conn C₀ Z + finrank (ZMod 2) C₀ = r C₀ Z + r C₀ Zᶜ := by
    rw [conn_eq]
    exact Binary.cutOrder_add_finrank C₀ Z
  have := sum K
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
