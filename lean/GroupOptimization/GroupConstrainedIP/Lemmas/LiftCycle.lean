import GroupOptimization.GroupConstrainedIP.Lemmas.Projection
import GroupOptimization.GroupConstrainedIP.LinkedCycle

/-!
# Lifting a cycle through a vertex projection

Keeping track of the allowed arcs makes the construction apply to an arbitrary
subgraph. Intersecting the cluster vertex sets with its vertex set discards any
extraneous isolated vertices.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Residual

open GainGraphs DirectedPaths
open scoped Classical

variable {V E : Type} {D : GainMultidigraph V E Unit} {r w l : ℕ}
  {H : _root_.Digraph V} {F : Region V E}

theorem liftLinkage [DecidableEq V] {S : Set E}
    (he : ∀ x y, H.Adj x y → ∃ a ∈ S, D.tail a = x ∧ D.head a = y) (L : Linkage H r) :
    ∃ U : ArcLinkage D r, U.starts = L.starts ∧ U.ends = L.ends ∧
      (∀ i, (U.path i).toWalk.verts = (L.paths i).verts) ∧ (track U).edges ⊆ S := by
  choose p hs ht hv ha using fun i ↦ liftPath he (L.paths i)
  let U : ArcLinkage D r := ⟨p,fun i j h ↦ by simpa only [hv] using L.disjoint h⟩
  refine ⟨U,?_,?_,hv,?_⟩
  · ext x
    simp [ArcLinkage.starts,Linkage.starts,U,hs]
  · ext x
    simp [ArcLinkage.ends,Linkage.ends,U,ht]
  · rintro a ⟨i,hi⟩
    exact ha i a hi

theorem containsTrack (hf : F.Subgraph D) {U : ArcLinkage D r}
    (he : (track U).edges ⊆ F.edges)
    (hs : ∀ x ∈ U.starts, x ∈ U.ends → x ∈ F.nodes) : (track U).inside F := by
  refine ⟨?_,he⟩
  rintro x ⟨i,hx⟩
  rcases List.mem_cons.mp hx with rfl|hy
  · have h := start_mem_verts (U.path i).toWalk
    rw [walk_verts_eq] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      rw [← e]
      exact (hf _ (he ⟨i,ha⟩)).1
    · exact hs _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(List.mem_singleton.mp h).symm⟩)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (hf _ (he ⟨i,ha⟩)).2

theorem terminals {C : Cluster D w} {x : V} (h : x ∈ C.I ∨ x ∈ C.O) : x ∈ C.part.nodes := by
  obtain ⟨L,hs,ht,hl⟩ := C.link C.I C.O (Finset.Subset.refl _) (Finset.Subset.refl _) (C.size.1.trans C.size.2.symm)
  rw [← hs,← ht] at h
  apply hl.1
  rcases h with h|h
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j,start_mem_verts _⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨j,finish_mem_verts _⟩

variable [DecidableEq V]

def liftCluster (hf : F.Subgraph D) (he : H ≤ graph D F)
    (C : WallBridge.VertexCluster H w) : Cluster D w := by
  let part : Region V E := ⟨C.nodes ∩ F.nodes,
    {a | a ∈ F.edges ∧ C.graph.Adj (D.tail a) (D.head a)}⟩
  have sub : part.Subgraph D := by
    rintro a ⟨ha,h⟩
    exact ⟨⟨(C.sub h).1,(hf a ha).1⟩,⟨(C.sub h).2.1,(hf a ha).2⟩⟩
  refine ⟨part,C.inputs,C.outputs,⟨C.left,C.right⟩,C.apart,sub,?_⟩
  have adj : C.graph ≤ graph D part := by
    intro x y h
    obtain ⟨a,ha,rfl,rfl⟩ := he (C.sub h).2.2
    exact ⟨a,⟨ha,h⟩,rfl,rfl⟩
  intro I O hi ho eq
  obtain ⟨L,hs,ht⟩ := C.linked I O hi ho eq
  obtain ⟨U,h1,h2,_,hu⟩ := liftLinkage (S := part.edges) (D := D) (H := C.graph)
    (fun _ _ h ↦ adj h) L
  refine ⟨U,h1.trans hs,h2.trans ht,containsTrack sub hu ?_⟩
  rw [h1,hs,h2,ht]
  exact fun _ hx hy ↦ (Finset.disjoint_left.mp C.apart (hi hx) (ho hy)).elim

theorem next (i : Fin l) : WallBridge.after i = finRotate l i := by
  have : NeZero l := ⟨i.pos.ne'⟩
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add,Fin.val_one']
  exact (Nat.add_mod_mod _ _ _).symm

theorem liftCycle (hf : F.Subgraph D) (he : H ≤ graph D F)
    (hl : 0 < l) (P : WallBridge.VertexCycle H w l) : HasCycle D F w l := by
  let C := fun i ↦ liftCluster hf he (P.cluster i)
  choose L hs ht hv ha using fun i ↦ liftLinkage (S := F.edges) (D := D) (H := H)
    (fun _ _ h ↦ he h) (P.link i (.inl rfl))
  have ends (i) : (L i).starts = (C i).O ∧ (L i).ends = (C (finRotate l i)).I :=
    ⟨(hs i).trans (P.from_out _ _), (ht i).trans (by rw [P.to_in,next]; rfl)⟩
  have uses (i v) (h : (L i).UsesVertex v) : (P.link i (.inl rfl)).UsesVertex v := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,hv i j ▸ hj⟩
  have apart : Pairwise fun i j ↦ Disjoint (C i).part.nodes (C j).part.nodes :=
    fun i j hij ↦ (P.distinct hij).mono Set.inter_subset_left Set.inter_subset_left
  have sep : ∀ i j, i ≠ j → Disjoint (track (L i)).nodes (track (L j)).nodes :=
    fun i j hij ↦ Set.disjoint_left.mpr fun v hi hj ↦
      P.separate i _ j _ hij v (uses i v hi) (uses j v hj)
  let Q : Chain D w l true := {
    pos := hl
    cluster := C
    apart := apart
    join := fun i ↦ some (L i)
    existsJoin := by simp
    ends := by rintro i _ h; cases h; exact ends i
    separate := by rintro i j _ _ hij h h'; cases h; cases h'; exact sep i j hij
    interiors := by
      rintro i _ h
      cases h
      intro a j v hv' hmem
      rw [hv] at hv'
      exact P.avoids i _ a j v hv' hmem.1 }
  refine ⟨Q,?_,?_⟩
  · rintro x (⟨i,_,hx⟩|⟨i,_,U,h,hu⟩)
    · exact hx.2
    · change some (L i) = some U at h
      cases h
      apply (containsTrack hf (ha i) ?_).1 hu
      rw [(ends i).1]
      exact fun _ h _ ↦ (terminals (C := C i) (.inr h)).2
  · rintro a (⟨i,_,hx⟩|⟨i,_,U,h,hu⟩)
    · exact hx.1
    · change some (L i) = some U at h
      cases h
      exact ha i hu

end GroupOptimization.GroupConstrainedIP.Residual
