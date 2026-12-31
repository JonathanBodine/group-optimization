import GeneralDeltaIP.PathSpace.Binary
import GeneralDeltaIP.PathPickRows.Results
import GeneralDeltaIP.PathIdentify.Results
import GeneralDeltaIP.BinaryAlgebra.Results

/-! # Realizing a graphic space at a given coordinate basis -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix Polyhedra TreePaths

theorem pathBasis : PathBasis := by
  intro m n r G s bij
  obtain ⟨f, inj, nz⟩ := pickRows G s bij
  let P := identify G f
  obtain ⟨tree, sub⟩ := identify_ok G f s inj nz
  let M := pathMatrix (P.select s) P
  have unit : M.submatrix id s = 1 := by
    obtain ⟨det, _, eq, _⟩ := networkMatrices r n (P.select s) P 0 tree
    unfold M
    rw [eq, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    exact nonsing_inv_mul _ (Int.isUnit_iff_natAbs_eq.mpr det)
  refine ⟨P, tree, unit, ?_⟩
  have le : Binary.rowSpace M ≤ Binary.rowSpace G.incidence := by
    rw [show M = pathMatrix (P.select s) P from rfl, pathSpace _ _ tree, ← incidence_tension P]
    exact sub
  apply le_antisymm le
  intro y hy
  let z := (y ∘ s) ᵥ* (M.map (Int.castRingHom (ZMod 2)))
  have hz : z ∈ Binary.rowSpace M := (BinaryCode.mem_space_iff _ _).mpr ⟨y ∘ s, rfl⟩
  have same : z ∘ s = y ∘ s := by
    change (y ∘ s) ᵥ* ((M.submatrix id s).map (Int.castRingHom (ZMod 2))) = _
    rw [unit]
    simp
  have eq : (⟨z, le hz⟩ : Binary.rowSpace G.incidence) = ⟨y, hy⟩ := bij.1 same
  have zy : z = y := congrArg Subtype.val eq
  exact zy ▸ hz

end GroupOptimization.GeneralDeltaIP.PathTest
