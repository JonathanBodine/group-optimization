-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.SplitTools
import GraphMinor.HP25.Prop23
import GraphMinor.Surface.ChartCells

/-!
# Splitting a rib along an induced path

Let `R` be a rib with frame `C = a A b B` (up to rotation), and let `P = a m b` be an induced path
of the rib between the non-consecutive frame vertices `a`, `b`, with no inner vertex on `C`. Then
`P` cuts the rib into two ribs: one with frame `a A b m⁻¹` and one with frame `b B a m`, which share
exactly the vertices of `P` and have no edge between their other vertices
(`IsRibEmbedding.split`).

This is the step of the proof of Proposition 3.6 (page 12): "Considering a plane embedding of the
latter, the path $P$ separates $R$ into two planar graphs whose outer faces are bounded by the two
cycles distinct from $C$ and induced by $C$ and $P$, all their faces are faces of $R$ and hence
triangles, and all their triangles are triangles of $R$ and hence faces: those two planar graphs
are ribs." It is also the end of the proof of Proposition 3.4, with `P` an edge.

The proof. The images of `C`, of the two arcs of `C` between `a` and `b`, and of `P` form a theta
curve (`Surface.IsTheta`). The vertices drawn in the closed inner domain of one side form one part.
A connected set inside the image of `C` that misses the image of `P` stays on one side
(`IsTheta.sep`). Since `P` is induced, an edge between two vertices of a part is drawn inside that
part. Then `PlaneEmbedding.isRibEmbedding_restrict` gives the faces of a rib.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph Set Surface

variable {V : Type*} {G : SimpleGraph V} {R : Set V}

/-! ### Lists -/

theorem IsPathList.reverse {l : List V} (h : IsPathList G R l) : IsPathList G R l.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.1.imp fun _ _ h => h.symm),
    fun x hx => h.2.2 x (List.mem_reverse.mp hx)⟩

/-- Two paths `x X y` and `y Y x` with disjoint inner vertices form a cycle `x X y Y`. -/
theorem isCycleList_of_two_paths {x y : V} {X Y : List V} (h₁ : IsPathList G R (x :: X ++ [y]))
    (h₂ : IsPathList G R (y :: Y ++ [x])) (hdisj : ∀ v ∈ X, v ∉ Y) (hxy : x ≠ y)
    (h3 : X ≠ [] ∨ Y ≠ []) : IsCycleList G (x :: X ++ y :: Y) := by
  have hn₁ := h₁.1
  have hn₂ := h₂.1
  rw [List.cons_append, List.nodup_cons, List.nodup_append] at hn₁ hn₂
  have hxX : x ∉ X := fun h => hn₁.1 (List.mem_append_left _ h)
  have hyX : y ∉ X := fun h => hn₁.2.2.2 y h y (by simp) rfl
  have hyY : y ∉ Y := fun h => hn₂.1 (List.mem_append_left _ h)
  have hxY : x ∉ Y := fun h => hn₂.2.2.2 x h x (by simp) rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases h3 with h | h
    · have := List.length_pos_of_ne_nil h; simp; omega
    · have := List.length_pos_of_ne_nil h; simp; omega
  · rw [List.cons_append, List.nodup_cons, List.nodup_append, List.nodup_cons]
    refine ⟨fun h => ?_, hn₁.2.1, ⟨hyY, hn₂.2.1⟩, fun u hu v hv huv => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hxX h
      · rcases List.mem_cons.mp h with h | h
        · exact hxy h
        · exact hxY h
    · subst huv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hyX hu
      · exact hdisj u hu hv
  · intro p hp
    have hz := zip_rotate_one_cons x (X ++ y :: Y)
    rw [List.cons_append] at hp
    rw [hz] at hp
    have hch : (x :: (X ++ y :: Y) ++ [x]).IsChain G.Adj := by
      have e : x :: (X ++ y :: Y) ++ [x] = (x :: X) ++ [y] ++ (Y ++ [x]) := by simp
      rw [e]
      refine List.IsChain.append_overlap (by simpa using h₁.2.1) (by simpa using h₂.2.1) (by simp)
    exact isChain_iff_zip.mp hch p hp

namespace PlaneEmbedding

variable (φ : PlaneEmbedding G R)

/-- The image of the cycle `x X y Y` is the union of the images of the paths `x X y` and
`y Y x`. -/
theorem cycleImage_two_paths (x y : V) (X Y : List V) :
    φ.cycleImage (x :: X ++ y :: Y) = φ.pathImage (x :: X ++ [y]) ∪ φ.pathImage (y :: Y ++ [x]) := by
  rw [List.cons_append, cycleImage_cons]
  have e : x :: (X ++ y :: Y) ++ [x] = (x :: X) ++ y :: (Y ++ [x]) := by simp
  rw [e, pathImage_append]
  simp

end PlaneEmbedding

namespace PlaneEmbedding

variable (φ : PlaneEmbedding G R)

/-- The line of an edge of a list lies on the image of the list. -/
theorem line_subset_pathImage {l : List V} {u v : V} (h : IsListEdge l u v) :
    φ.line u v ⊆ φ.pathImage l := by
  obtain ⟨p, hp, he⟩ := h
  intro z hz
  simp only [pathImage, mem_iUnion]
  refine ⟨p, hp, ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rwa [← e1, ← e2]
  · rwa [← e1, ← e2, φ.line_comm]


end PlaneEmbedding

end GraphMinor.HP25
