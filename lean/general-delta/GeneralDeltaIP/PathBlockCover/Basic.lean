import GeneralDeltaChallenges.PathBlocks
import GeneralDeltaIP.PathCubeFiber.Results
import GeneralDeltaIP.PathAttach.Results

/-! # All axes in one inner block have the same exterior position -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset PathCube
open scoped Classical

theorem face : Face := by
  intro r n k p D P X a c f draw A hA B dis
  obtain ⟨u,_,rfl⟩ := mem_image.mp hA
  choose x hx y hy edge using fun i ↦ draw.shape.steps i (mem_univ i)
  have mem {i} (h : Stable.CanReach (adjacency D P) u i) : i ∈ block D P u :=
    mem_filter.mpr ⟨mem_univ _,h⟩
  have via {j} (hj : j ∈ P.inner) {i} (hi : Stable.CanReach (adjacency D P) u i)
      (nz : D i j ≠ 0) : keep B (x i) = keep B (a j) := by
    have off := disjoint_left.mp dis (mem hi)
    have value := (draw.inner j hj).1
    refine singleFiber draw.shape B i (mem_univ _) off _ (hx i) _ (hy i)
      _ (draw.start j) _ (draw.finish j) ?_ ?_ ?_ ?_
    · intro eq
      have e := congrFun (edge i) i
      simp [oneBit,eq] at e
    · apply keep_congr.mpr
      intro l hl
      have ne : l ≠ i := fun e ↦ off (e ▸ hl)
      apply Eq.symm
      apply sub_eq_zero.mp
      simpa [oneBit,ne] using congrFun (edge i) l
    · intro eq
      apply nz
      change D.col j i = _
      rw [← value,Pi.sub_apply,eq,sub_self]
    apply keep_congr.mpr
    intro l hl
    by_contra diff
    have ne : D l j ≠ 0 := by
      change D.col j l ≠ _
      rw [← value,Pi.sub_apply]
      exact sub_ne_zero.mpr (Ne.symm diff)
    have adj : (i,l) ∈ adjacency D P := mem_filter.mpr ⟨mem_univ _,j,hj,nz,ne⟩
    exact disjoint_left.mp dis (mem (hi.tail adj)) hl
  refine ⟨keep B (x u),fun i hi ↦ ⟨_,hx i,_,hy i,edge i,?_⟩⟩
  have reach : Stable.CanReach (adjacency D P) u i := (mem_filter.mp hi).2
  clear hi
  induction reach with
  | refl => rfl
  | tail prev step ih =>
    obtain ⟨j,hj,left,right⟩ := (mem_filter.mp step).2
    exact (via hj (prev.tail step) right).trans ((via hj prev left).symm.trans ih)

end GroupOptimization.GeneralDeltaIP.PathPlacement
