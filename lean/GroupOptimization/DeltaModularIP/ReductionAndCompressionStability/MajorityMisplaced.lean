import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.BoundarySpace
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.MajorityCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- B.7, majority assignment (b). The marks in I belonging to factors
assigned to the opposite shore have projection rank at most the cut order. -/
theorem majorityMisplaced [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (I : Set F) (S : Set E)
    (L : Set F) (assignment : MajorityAssignment D I S L) :
    r Vbar (I \ L) ≤ conn Vbar I := by
  let M := I \ L
  have sub : columnSpan Vbar M ≤ bd Vbar I := by
    rw [bd, columnSpan, columnSpan, columnSpan,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply le_inf
    · apply Submodule.dualAnnihilator_anti
      intro y hy
      exact LinearMap.mem_ker.mpr (funext fun i ↦
        congrFun (LinearMap.mem_ker.mp hy) ⟨i.val, i.property.1⟩)
    apply Submodule.dualAnnihilator_anti
    intro y hy
    have mem : y.val ∈ Pair.onSet Vbar I := by
      refine Pair.mem_onSet.mpr ⟨y.property, fun j hj ↦ by_contra fun h ↦ ?_⟩
      exact hj (congrFun (LinearMap.mem_ker.mp hy) ⟨j, h⟩)
    apply LinearMap.mem_ker.mpr
    exact funext fun i ↦ by_contra fun nz ↦
      i.property.2 (majorityCut_aux_support compression assignment mem nz)
  rw [(boundarySpace Vbar I).2]
  have dim := Submodule.finrank_mono sub
  rw [columnSpan, LinearMap.finrank_range_dualMap_eq_finrank_range,
    LinearMap.range_comp, Submodule.range_subtype] at dim
  exact dim

end GroupOptimization.DeltaModularIP.Reduction
end
