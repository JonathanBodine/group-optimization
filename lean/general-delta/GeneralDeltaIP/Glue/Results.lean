import GeneralDeltaIP.Glue.Markers
import GeneralDeltaIP.Glue.Rows

/-! # Regularity of edge and triangle gluings (3c3fa9d82f1120de, parts 3–4) -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Glue

variable {ι κ : Type}
variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

/-- The third agreement follows from the two independent checks. -/
theorem matching_triangle_weak {a : Fin 3 → ι} {b : Fin 3 → κ}
    (ha : Triangle U a) (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    matching U V a b = matching U V (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  ext x
  rw [mem_matching,mem_matching]
  refine ⟨fun h ↦ ⟨h.1,fun i ↦ h.2 i.castSucc⟩,fun h ↦ ⟨h.1,fun i ↦ ?_⟩⟩
  obtain ⟨hx,hy⟩ := mem_directSum.mp h.1
  fin_cases i
  · exact h.2 0
  · exact h.2 1
  · exact (ha.relation hx).trans ((congrArg₂ (· + ·) (h.2 0) (h.2 1)).trans
      (hb _ hy).symm)

theorem matching_triangle {a : Fin 3 → ι} {b : Fin 3 → κ}
    (ha : Triangle U a) (hb : Triangle V b) :
    matching U V a b = matching U V (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) :=
  matching_triangle_weak ha (fun _ hy ↦ hb.relation hy)

variable [Fintype ι] [Fintype κ]

/-- Repeating an equality gives two compatible checks. No non-loop
assumption is needed for this way of imposing a single equality. -/
theorem Regular.matching_edge (hU : Regular U) (hV : Regular V) (i : ι) (j : κ) :
    Regular (matching U V (fun _ : Unit ↦ i) (fun _ ↦ j)) := by
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  have h := regular_matching hA hB (edge_compatible A i) (edge_compatible B j)
  convert h using 1
  ext x
  simp only [mem_matching,forall_const]

theorem Regular.matching_triangle_weak (hU : Regular U) (hV : Regular V)
    {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle U a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Regular (matching U V a b) := by
  rw [Binary.matching_triangle_weak ha hb]
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  obtain ⟨_,he⟩ := triangle_compatible hA ha
  obtain ⟨_,hf⟩ := compatible_of_relation hB hb
  exact regular_matching hA hB he hf

theorem Regular.matching_triangle (hU : Regular U) (hV : Regular V)
    {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle U a) (hb : Triangle V b) :
    Regular (matching U V a b) :=
  hU.matching_triangle_weak hV ha (fun _ hy ↦ hb.relation hy)

theorem edgeGluing : EdgeGluing := by
  intro ι κ _ _ U V i j hU hV _ _
  exact (hU.matching_edge hV i j).glue

theorem triangleGluing : TriangleGluing := by
  intro ι κ _ _ U V a b hU hV ha hb
  exact (hU.matching_triangle hV ha hb).glue

end GroupOptimization.GeneralDeltaIP.Binary
