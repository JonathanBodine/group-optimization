import GeneralDeltaChallenges.PruneGrid
import GeneralDeltaIP.GridPack.Results
import GeneralDeltaIP.GridTransfer.Minor

/-! # Three independent subgrids with or without a common ground -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Grid Grid.Packing Function Replication Relations

theorem threeGrids : ThreeGrids := by
  intro m
  obtain ⟨f,inj,eq⟩ := packing m 3 (by decide)
  have same : triples (gradient m) = repeated (gradient m) 3 := by
    ext x
    rw [repeated,Submodule.mem_iInf]
    rfl
  refine ⟨3*(m+1)-1,?_⟩
  rw [same,← eq]
  exact Minor.refl.has.read_inj inj

namespace Triple

variable {m : ℕ}

/-- Read the edges and all their vertex potentials on each of three
disjoint squares. Only the ground vertex is shared. -/
def label (x : Fin 3 × Cone m) : Cone (3*(m+1)-1) :=
  Sum.elim (fun e ↦ Sum.inl (edge (x.1,e))) (fun v ↦ Sum.inr (vertex (x.1,v))) x.2

theorem injective : Injective (label (m := m)) := by
  rintro ⟨i,e|v⟩ ⟨j,f|w⟩ eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (edge_inj (Sum.inl.inj eq))
    rfl
  · cases eq
  · cases eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (vertex_inj (Sum.inr.inj eq))
  rfl

theorem restrict (p : Bits (Vertex (3*(m+1)-1))) (i : Fin 3) (j : Cone m) :
    rays _ p (label (i,j)) = rays m (fun v ↦ p (vertex (i,v))) j := by
  cases j with
  | inl e => exact read_edge p i e
  | inr => rfl

theorem cone_eq (m : ℕ) : copies (cone (3*(m+1)-1)) label = triples (cone m) := by
  ext z
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    intro i
    exact ⟨fun v ↦ p (vertex (i,v)),funext fun j ↦ (restrict p i j).symm⟩
  intro hz
  have localRay (i : Fin 3) : ∃ p : Bits (Vertex m), rays m p = fun j ↦ z (i,j) := hz i
  choose p hp using localRay
  let q : Bits (Fin 3 × Vertex m) := fun x ↦ p x.1 x.2
  let P := Function.extend vertex q 0
  have agree (i : Fin 3) : (fun v ↦ P (vertex (i,v))) = p i :=
    funext fun v ↦ vertex_inj.extend_apply q 0 (i,v)
  refine ⟨rays _ P,⟨P,rfl⟩,?_⟩
  funext x
  obtain ⟨i,j⟩ := x
  rw [read_apply,restrict,agree,hp]

end Triple

theorem threeCones : ThreeCones := by
  intro m
  refine ⟨3*(m+1)-1,?_⟩
  rw [← Triple.cone_eq]
  exact Minor.refl.has.read_inj Triple.injective

end GroupOptimization.GeneralDeltaIP.Prune
