module

public import GroupOptimization.Wall.Common
import all GroupOptimization.EP.WallReturns
import all GroupOptimization.Corollaries.ErdosPosa

/-!
# Physical arcs of the wall

A subdivision in the underlying digraph specifies a vertex list for
each edge. A realization chooses the actual arc list, allowing any
of the parallel arcs on each step. An interior crop always uses the
specified realization, even after a change of scale.
-/

namespace GroupOptimization.Wall

open LinkageWall RootedWall GainGraphs WallAccess PackingTransversals Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {q w : ℕ}
  {T : WallSubdivision D.digraph q}

public abbrev Edge (q : ℕ) :=
  {ab : WallVert q × WallVert q // (CylindricalWall q).Adj ab.1 ab.2}

public structure Realization (T : WallSubdivision D.digraph q) where
  path : Edge q → ArcPath D
  endpoints : ∀ e, (path e).start = T.branch e.val.1 ∧ (path e).finish = T.branch e.val.2
  trace : ∀ e, (path e).toWalk.verts = (T.arcPath e.property).verts

@[expose] public noncomputable def Realization.arcs [Fintype E] (H : Realization T) : Finset E :=
  univ.filter fun e ↦ ∃ a, e ∈ (H.path a).arcs

@[expose] public def step (C : CropWindow) (s : Segment C.w) (i : Fin (C.steps s)) : Edge C.q :=
  ⟨(C.vertex s i.val,C.vertex s (i.val+1)),C.inc s i.isLt⟩

/-- Each segment is the concatenation, in order, of precisely the
chosen paths down the spokes or clockwise on its ring. -/
public structure Represents (C : CropWindow) {T : WallSubdivision D.digraph C.q}
    (H : Realization T) (W : InteriorWall D C.w) : Prop where
  nails : ∀ n, W.nail n = T.branch (C.cropBranch n)
  route : ∀ s, (W.path s).arcs =
    (List.ofFn (step C s)).flatMap fun a ↦ (H.path a).arcs

variable [AddCommGroup G]

omit [AddCommGroup G] in
public theorem realizes (T : WallSubdivision D.digraph q) : Nonempty (Realization (D := D) T) :=
  ⟨⟨(subdivOfWall T).path,(subdivOfWall T).ends,subdivOfWall_verts T⟩⟩

private def Realization.subdivision (H : Realization T) :
    PathSubdivision D (WallVert q) (Edge q) := by
  refine ⟨T.branch,fun e ↦ e.val.1,fun e ↦ e.val.2,H.path,H.endpoints,?_,?_,?_⟩
  · intro e he
    have hlen := T.positiveLength e.property
    rw [← H.trace] at hlen
    simp [Walk.verts,he] at hlen
  · intro e a
    rw [H.trace]
    exact T.avoidsBranch _ _
  · intro e f hn
    rw [H.trace,H.trace]
    exact T.disjointInteriors _ _ (fun h ↦ hn (Subtype.ext h))

public theorem crop (C : CropWindow) {T : WallSubdivision D.digraph C.q}
    (H : Realization T) : ∃ W, Represents C H W := by
  let B := changeWall (C.model T) H.subdivision.pattern.gain
  refine ⟨H.subdivision.expandWall B,fun _ ↦ rfl,?_⟩
  intro s
  change ((List.ofFn (step C s)).map id).flatMap _ = _
  rw [List.map_id]
  rfl

namespace Represents

variable {C : CropWindow} {T : WallSubdivision D.digraph C.q} {H : Realization T}
  {W : InteriorWall D C.w}

omit [AddCommGroup G] in
public theorem arc (h : Represents C H W) (s : Segment C.w) (e : E) :
    e ∈ (W.path s).arcs ↔ ∃ i, e ∈ (H.path (step C s i)).arcs := by
  rw [h.route]
  simp only [List.mem_flatMap,List.mem_ofFn]
  exact ⟨fun ⟨_,⟨i,hi⟩,h⟩ ↦ ⟨i,hi ▸ h⟩,fun ⟨i,h⟩ ↦ ⟨_,⟨i,rfl⟩,h⟩⟩

omit [AddCommGroup G] in
public theorem subset [Fintype E] (h : Represents C H W) : wallArcs W ⊆ H.arcs := by
  intro e he
  obtain ⟨s,hs⟩ := (mem_wallArcs W).mp he
  obtain ⟨i,hi⟩ := (h.arc s e).mp hs
  exact mem_filter.mpr ⟨mem_univ _,_,hi⟩

end Represents

@[expose] public def subcrop (C : CropWindow) (c h : ℕ) (hh : 0 < h) (hc : c+h ≤ C.w) :
    CropWindow :=
  ⟨C.q,C.b+c,h,by have := C.hb; omega,hh,by have := C.fits; omega⟩

omit [AddCommGroup G] in
public theorem nested [Fintype E] {C : CropWindow} {T : WallSubdivision D.digraph C.q}
    {H : Realization T} {W : InteriorWall D C.w}
    (hw : Represents C H W) {c h : ℕ} {hh : 0 < h} {hc : c+h ≤ C.w}
    {W' : InteriorWall D h} (hw' : Represents (subcrop C c h hh hc) H W') :
    wallArcs W' ⊆ bandArcs W c h := by
  let U := subcrop C c h hh hc
  intro e he
  obtain ⟨s,hs⟩ := (mem_wallArcs _).mp he
  obtain ⟨i,hi⟩ := (hw'.arc s e).mp hs
  let a := U.edge s i
  obtain ⟨h₁,h₂,h₃⟩ := (U.selected_edges a).mp ⟨s,i,rfl⟩
  change inRows (C.b+c) h a.val.1.1.1.val at h₁
  change inRows (C.b+c) h a.val.2.1.1.val at h₂
  have incl (t : ℕ) (ht : inRows (C.b+c) h t) : inRows C.b C.w t := by unfold inRows at *; omega
  obtain ⟨t,j,hj⟩ := (C.selected_edges a).mpr
    ⟨incl _ h₁,incl _ h₂,h₃.imp_right (fun hv ↦ by change a.val.1.1.2.val < 2*h at hv; omega)⟩
  refine (mem_bandArcs W).mpr ⟨t,(edge_rows C c h t j).mpr
    (hj ▸ And.intro h₁ h₂),(hw.arc t e).mpr ⟨j,?_⟩⟩
  change e ∈ (H.path (C.edge t j)).arcs
  rw [hj]
  exact hi

end GroupOptimization.Wall
