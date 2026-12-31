import GeneralDeltaIP.GridPack.Blocks

/-! # Independent copies of the gradient space

Restriction of a potential gives a gradient on each block. Conversely,
vertex-disjointness permits extending independently chosen potentials
to one potential on the large grid.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Replication Packing

theorem packing : Packing := by
  intro n r _
  refine ⟨edge,edge_inj,?_⟩
  ext z
  rw [repeated,Submodule.mem_iInf]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    intro i
    exact ⟨fun v ↦ p (vertex (i,v)),funext fun e ↦ (read_edge p i e).symm⟩
  intro hz
  have localGrad (i : Fin r) : ∃ p : Vertex n → ZMod 2,
      difference n p = fun e ↦ z (i,e) := hz i
  choose p hp using localGrad
  let q : Fin r × Vertex n → ZMod 2 := fun x ↦ p x.1 x.2
  let P := Function.extend vertex q 0
  have agree (i : Fin r) : (fun v ↦ P (vertex (i,v))) = p i :=
    funext fun v ↦ vertex_inj.extend_apply q 0 (i,v)
  refine ⟨difference _ P,⟨P,rfl⟩,?_⟩
  funext x
  obtain ⟨i,e⟩ := x
  change difference _ P (edge (i,e)) = z (i,e)
  rw [read_edge,agree,hp]

end GroupOptimization.GeneralDeltaIP.Grid
