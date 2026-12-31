import GeneralDeltaIP.LinkCover.Next

/-! # The successor relation and traversed arcs

A path contributes one step for each consecutive pair of vertices.
Simplicity makes these steps nontrivial. The only other steps are
the fixed points at vertices outside all paths.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.LinkCover

open DirectedPaths

variable {V : Type} {D : Digraph V} {n : ℕ} {L : Linkage D n} {x y : V}

theorem Next.arc (h : Next L x y) : x = y ∨ L.arcGraph.Adj x y := by
  rcases h with h | ⟨i, k, hk, rfl, rfl⟩
  · exact Or.inl h.1
  right
  refine ⟨i, ?_⟩
  have inside : k < ((L.paths i).verts.zip (L.paths i).verts.tail).length := by
    simp only [List.length_zip, List.length_tail, lt_min_iff]
    omega
  simpa only [DirWalk.HasArc, List.getElem_zip, List.getElem_tail] using List.getElem_mem inside

theorem next_of_arc (h : L.arcGraph.Adj x y) : Next L x y ∧ x ≠ y := by
  obtain ⟨i, arc⟩ := h
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp arc
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hk
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨Or.inr ⟨i, k, by omega, rfl, rfl⟩, fun same ↦ ?_⟩
  have bad := (L.paths i).nodup.getElem_inj_iff.mp same
  omega

end GroupOptimization.GeneralDeltaIP.Flow.LinkCover
