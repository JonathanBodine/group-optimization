module

public import GroupOptimization.WallSweep.Main
import all GroupOptimization.Digraph.OrderedTraversalFence

namespace GroupOptimization.GroupConstrainedIP.Residual

open DirectedPaths FenceTraversals

variable {V : Type} {u v : ℕ}

public theorem contacts [DecidableEq V] {H : _root_.Digraph V} (L : Linkage H u) (T : Linkage H v)
    (hv : 0 < v) (ho : OrderedTraversals L T) :
    ∃ J : Linkage H u, IsContactHullFamily L T J ∧
      ∀ i x, x ∈ (L.paths i).verts → T.UsesVertex x → x ∈ (J.paths i).verts := by
  obtain ⟨J,hj,_⟩ := hulls hv ho
  refine ⟨J,hj,fun i x hx ht ↦ ((hj i).2 x).mpr ?_⟩
  let a := (L.paths i).verts.idxOf x
  let j : Fin (L.paths i).verts.length := ⟨a,List.idxOf_lt_length_of_mem hx⟩
  have he : (L.paths i).verts.get j = x := lookup hx
  exact ⟨j,j,j,le_rfl,le_rfl,he.symm ▸ ht,he,he.symm ▸ ht⟩

public theorem precedes [DecidableEq V] {H : _root_.Digraph V} {P A B : DirPath H}
    (h : FenceClosure.PrecedesOn P A B) {x y : V} (hx : x ∈ P.verts) (hy : y ∈ P.verts)
    (ha : x ∈ A.verts) (hb : y ∈ B.verts) :
    P.verts.idxOf x < P.verts.idxOf y := ordered_pos h hx hy ha hb

end GroupOptimization.GroupConstrainedIP.Residual
