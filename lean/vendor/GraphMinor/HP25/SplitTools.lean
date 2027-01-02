-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.Prop32
import GraphMinor.Surface.ChartCells
public import GraphMinor.HP25.EdgeFaces

/-!
# Tools for splitting a rib along a path

* `PlaneEmbedding.restrict`: an embedding of `G` on `R` restricted to a subset `R'` of `R`.
* `PlaneEmbedding.pathImage_reverse`: the image of a reversed path list.
* `IsListEdge l u v`: `uv` joins two consecutive entries of the list `l`, with lemmas for appended
  and reversed lists.
* Facts about a theta curve (`Surface.IsTheta`): the two closed inner domains cover the closed
  inner domain of the outer curve and meet in the middle arc, and a connected set inside the outer
  curve that misses the middle arc lies on one side (`IsTheta.sep`).
* `PlaneEmbedding.isRibEmbedding_restrict`: an embedding restricted to the vertices drawn in the
  closed inner domain of the image `F₁` of a cycle `C₁` has the faces of a rib with frame `C₁`, when
  the lines of its edges stay in that closed domain and the drawing inside `F₁` uses only these
  vertices and edges.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set Surface

variable {V : Type*} {G : SimpleGraph V} {R : Set V}

/-! ### Edges of a list -/

/-- `uv` joins two consecutive entries of `l`. -/
@[expose] def IsListEdge (l : List V) (u v : V) : Prop :=
  ∃ p ∈ l.zip l.tail, s(u, v) = s(p.1, p.2)

theorem IsListEdge.symm {l : List V} {u v : V} (h : IsListEdge l u v) : IsListEdge l v u := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, by rw [Sym2.eq_swap]; exact he⟩

theorem IsListEdge.append_left {l₁ l₂ : List V} {u v : V} (h : IsListEdge l₁ u v) :
    IsListEdge (l₁ ++ l₂) u v := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff.mp (show (p.1, p.2) ∈ l₁.zip l₁.tail from hp)
  refine ⟨p, mem_zip_tail_iff.mpr ⟨i, by simp; omega, ?_, ?_⟩, he⟩
  · rw [List.getElem_append_left (by omega)]; exact h1
  · rw [List.getElem_append_left (by omega)]; exact h2

theorem IsListEdge.reverse {l : List V} {u v : V} (h : IsListEdge l u v) :
    IsListEdge l.reverse u v := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff.mp (show (p.1, p.2) ∈ l.zip l.tail from hp)
  refine ⟨(p.2, p.1), mem_zip_tail_iff.mpr ⟨l.length - 2 - i, by simp; omega, ?_, ?_⟩,
    by rw [he, Sym2.eq_swap]⟩
  · rw [List.getElem_reverse, ← h2]
    congr 1
    omega
  · rw [List.getElem_reverse, ← h1]
    congr 1
    omega

/-- An edge of the list `x :: t ++ [x]` is an edge of the cycle `x :: t`. -/
theorem isCycleEdge_of_isListEdge {x : V} {t : List V} {u v : V}
    (h : IsListEdge (x :: t ++ [x]) u v) : PlaneEmbedding.IsCycleEdge (x :: t) u v := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p, ?_, he⟩
  rw [zip_rotate_one_cons]
  exact hp

/-! ### Restricted embeddings and reversed paths -/

namespace PlaneEmbedding

/-- The embedding restricted to a subset `R'` of the vertex set. -/
@[expose] def restrict (φ : PlaneEmbedding G R) {R' : Set V} (h : R' ⊆ R) : PlaneEmbedding G R' where
  pt := φ.pt
  line := φ.line
  finite := φ.finite.subset h
  injOn := φ.injOn.mono h
  line_comm := φ.line_comm
  isLine := fun u hu v hv huv => φ.isLine u (h hu) v (h hv) huv
  inter := fun u hu v hv u' hu' v' hv' h1 h2 hne =>
    φ.inter u (h hu) v (h hv) u' (h hu') v' (h hv') h1 h2 hne
  avoid := fun u hu v hv huv w hw => φ.avoid u (h hu) v (h hv) huv w (h hw)

variable (φ : PlaneEmbedding G R)

theorem pathImage_reverse : ∀ l : List V, φ.pathImage l.reverse = φ.pathImage l
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      φ.pathImage_append t.reverse y [x], pathImage_cons_cons, pathImage_single, union_empty,
      ← List.reverse_cons, pathImage_reverse (y :: t), pathImage_cons_cons, φ.line_comm,
      union_comm]

end PlaneEmbedding

end GraphMinor.HP25

/-! ### Theta curves -/


namespace GraphMinor.HP25

open SimpleGraph Set Surface

variable {V : Type*} {G : SimpleGraph V} {R : Set V}

namespace PlaneEmbedding

variable (φ : PlaneEmbedding G R)

/-- An open connected set that misses the drawn set and has its frontier in the drawn set is a
face. -/
theorem mem_faces_of_frontier {f : Set ℂ} (hfo : IsOpen f) (hfc : IsConnected f)
    (hfU : f ⊆ φ.Uᶜ) (hfr : frontier f ⊆ φ.U) : f ∈ φ.faces := by
  obtain ⟨z, hz⟩ := hfc.nonempty
  have hfU' : f ⊆ univ \ φ.U := fun w hw => ⟨mem_univ _, hfU hw⟩
  refine ⟨z, hfU' hz, Subset.antisymm ?_ (hfc.isPreconnected.subset_connectedComponentIn hz hfU')⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hfo
    ⟨z, mem_connectedComponentIn (hfU' hz), hz⟩ ?_
  rintro w ⟨hw1, hw2⟩
  rw [closure_eq_self_union_frontier] at hw1
  rcases hw1 with h | h
  · exact h
  · exact absurd (hfr h) (connectedComponentIn_subset _ _ hw2).2

end PlaneEmbedding

end GraphMinor.HP25
