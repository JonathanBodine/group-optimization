module

public import GroupOptimization.WallContacts.Model
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Sampling the given subpaths

Use LinkageWall's homogeneous family of comparisons with one refinement.
Each recorded contact minimizes time among all contacts of the
specified pair of pieces. This controls even the unshortened paths
left over after selecting the ordered traversals.
-/

namespace GroupOptimization.WallBridge.Contacts

open DirectedPaths OrderedReturns FenceTraversals LinkageWall Elementary Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D : Digraph V}
    {p q r n m c : ℕ} {P : Linkage D p} {Q : Linkage D q}
    {R : Linkage D r} {F : Linkage D n} {β : V ⊕ V → ℤ}

theorem belongs {I J : DirPath D} (h : I.IsSubpath J) {x y : V}
    (e : I.toDirWalk.HasArc x y) : J.toDirWalk.HasArc x y := by
  obtain ⟨hx,hy,he⟩ := arc_pos e
  obtain ⟨a,ha,_⟩ := infix_offset h
  apply arc_of_pos (h.sublist.subset hx) (h.sublist.subset hy)
  rw [ha _ hy,ha _ hx,he,Nat.add_assoc]

theorem minimum (h : Crosses P Q) (d : V → ℤ) (i : Fin p) (j : Fin q) :
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧
      ∀ y ∈ (P.paths i).verts, y ∈ (Q.paths j).verts → d x ≤ d y := by
  let A := (P.paths i).verts.toFinset ∩ (Q.paths j).verts.toFinset
  have ok x : x ∈ A ↔ x ∈ (P.paths i).verts ∧ x ∈ (Q.paths j).verts := by simp [A]
  obtain ⟨v,hv,hw⟩ := h i j
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image d ⟨v,(ok _).mpr ⟨hv,hw⟩⟩
  exact ⟨x,((ok _).mp hx).1,((ok _).mp hx).2,fun y hy hz ↦ hmin y ((ok _).mpr ⟨hy,hz⟩)⟩

variable [Fintype V]

theorem row_mono (ho : IsOrdering R F.arcGraph β) (hp : Pieces P R) (i : Fin p) :
    MonotoneOnPath (P.paths i) (residualTime β) := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨a,ha,_⟩ := infix_offset (he i)
  intro x y hx hy hxy
  apply time_mono ho (e i) ((he i).sublist.subset hx) ((he i).sublist.subset hy)
  rw [ha _ hx,ha _ hy]
  exact Nat.add_le_add_left hxy _

end GroupOptimization.WallBridge.Contacts
