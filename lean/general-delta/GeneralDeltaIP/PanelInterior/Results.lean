import GeneralDeltaIP.PanelInterior.Lift
import GeneralDeltaIP.PanelBasics.Results

/-! # Ordered disjoint connections in a protected panel

The grid tracks have disjoint physical regions by uniqueness of mesh
cells. Intersecting each such region with the room keeps the lifted
connection and excludes every unprotected site.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

namespace PanelInterior

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}
    (P : Panel h w m n) (M : Mesh f h w) {S T : Set (Fin m × Fin n)}

theorem apart (dis : Disjoint S T) :
    Disjoint (P.region M S ∩ P.room M) (P.region M T ∩ P.room M) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨⟨i, hi, left, _⟩, _⟩ ⟨⟨j, hj, right, _⟩, _⟩
  have eq := P.index_inj (M.separate left right)
  exact Set.disjoint_left.mp dis hi (eq.symm ▸ hj)

theorem root_mem {i : Fin m × Fin n}
    (mem : (M.root (P.index i)).1 ∈ P.region M S) : i ∈ S := by
  obtain ⟨j, hj, cell, _⟩ := mem
  exact P.index_inj (M.separate cell (M.mem _)) ▸ hj

end PanelInterior

theorem panelInterior : PanelInterior := by
  intro I V f h w m n M P k tall even
  refine ⟨P.separated M, ?_⟩
  intro a ordered
  obtain ⟨A, dis, path⟩ := orderedTracks (a false) (a true) (ordered _) (ordered _) tall even
  refine ⟨fun i ↦ P.region M (A i) ∩ P.room M,
    fun _ _ ne ↦ PanelInterior.apart P M (dis ne), fun _ _ h ↦ h.2, ?_, ?_⟩
  · intro i
    obtain ⟨start, route, top, _⟩ := path i
    rw [Panel.ports, mate_twice, Panel.ports]
    exact PanelInterior.protect P M (PanelInterior.lift P M top start route)
  intro i d j mem
  obtain ⟨_, _, top, bottom⟩ := path i
  cases d with
  | false =>
    have hit := PanelInterior.root_mem P M (S := A i) (i := (P.upper, j)) mem.1
    exact (top _ hit rfl).symm
  | true =>
    have hit := PanelInterior.root_mem P M (S := A i) (i := (P.lower, j)) mem.1
    exact (bottom _ hit rfl).symm

end GroupOptimization.GeneralDeltaIP.Flow
