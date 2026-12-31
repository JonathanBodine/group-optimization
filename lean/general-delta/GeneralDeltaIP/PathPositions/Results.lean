import GeneralDeltaChallenges.PathPositions
import GeneralDeltaIP.PathLaminar.Results
import GroupOptimization.TU.NetworkMatrices

/-! # The rooted cut profiles realize all columns of the path matrix -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix TreePaths Polyhedra

private theorem read_pair {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n) (tree : T.Tree)
    (j : Fin n) : position T (P.head j) - position T (P.tail j) =
      ((pathMatrix T P).map (Int.castRingHom (ZMod 2))).col j := by
  funext i
  apply (by decide : ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y)
  rw [Matrix.col_apply,(PathHit.laminar T P tree).2 i j]
  by_cases tail : P.tail j ∈ PathHit.cuts T i <;>
    by_cases head : P.head j ∈ PathHit.cuts T i <;>
    simp [position,PathHit.crosses,tail,head]

theorem positions : Positions := by
  classical
  intro r n T P tree
  have self : pathMatrix T T = 1 := by
    rw [← cut_mul_forest tree.1]
    ext i j
    simp [Matrix.mul_apply,Digraph.incidence,mul_sub,sum_sub_distrib,mul_ite,pathMatrix,cutMatrix]
  have axis (i : Fin r) : position T (T.head i) - position T (T.tail i) = oneBit i := by
    rw [read_pair T T tree i,self]
    funext j
    simp [oneBit,Matrix.one_apply]
  have mem (v) : position T v ∈ nodes T := mem_image_of_mem _ (mem_univ v)
  refine ⟨⟨?_,fun _ _ i hi ↦ (hi (mem_univ i)).elim,?_,?_⟩,axis,read_pair T P tree⟩
  · have zero : position T 0 = 0 := by
      funext i
      have outside : 0 ∉ PathHit.cuts T i := fun hi ↦ (mem_filter.mp hi).2 (.refl _)
      simp [position,outside]
    exact zero ▸ mem 0
  · exact fun i _ ↦ ⟨_,mem _,_,mem _,axis i⟩
  simpa [nodes] using (card_image_le : (nodes T).card ≤ (univ : Finset (Fin (r+1))).card)

end GroupOptimization.GeneralDeltaIP.PathCube
