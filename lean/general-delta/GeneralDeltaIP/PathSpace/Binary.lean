import GeneralDeltaChallenges.PathTest
import GroupOptimization.TU.NetworkMatrices

/-! # Binary row spaces of incidence and tree path matrices -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix Polyhedra Subdivision
open scoped Classical

theorem incidence_tension {n m : ℕ} (G : Digraph m n) :
    Binary.rowSpace G.incidence = tension (ZMod 2) G.tail G.head := by
  have eval (x : Fin m → ZMod 2) :
      (∑ i, x i • (G.incidence.map (Int.castRingHom (ZMod 2))).row i) =
        diff (ZMod 2) G.tail G.head x := by
    funext j
    simp [Finset.sum_apply, Digraph.incidence, diff, mul_sub, Finset.sum_sub_distrib, mul_ite]
  ext y
  simp only [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun, eval,
    tension, LinearMap.mem_range]

theorem pathSpace : PathSpace := by
  intro r n T P tree
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun v ↦ if T.joined {k | k ≠ i} (T.head i) v then 1 else 0,?_⟩
    funext j
    simp [diff,pathMatrix]
  rw [← incidence_tension P,
    ← incidence_mul_path (T := T) (G := P) ⟨tree.1,fun _ ↦ tree.2 _ _⟩]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change _ ∈ Binary.rowSpace (pathMatrix T P)
  rw [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ (T.incidence i j : ZMod 2),?_⟩
  funext j
  simp [Finset.sum_apply,Matrix.mul_apply]

end GroupOptimization.GeneralDeltaIP.PathTest
