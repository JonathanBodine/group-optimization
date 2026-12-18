import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Gap

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

theorem reachPath {p : ArcPath D} (hs : p.start ∈ I) (ht : p.finish ∈ O)
    (he : ∀ e ∈ p.arcs, e ∈ L.edges) {v} (hv : v ∈ p.toWalk.verts) :
    (∃ i ∈ I, ∃ xs, Follows D i xs v ∧ ∀ e ∈ xs, e ∈ L.edges) ∧
    (∃ j ∈ O, ∃ ys, Follows D v ys j ∧ ∀ e ∈ ys, e ∈ L.edges) := by
  obtain ⟨xs,ys,eq,fx,fy⟩ := splitAt p.follows hv
  rw [eq] at he
  exact ⟨⟨_,hs,_,fx,fun _ h ↦ he _ (List.mem_append_left _ h)⟩,
    ⟨_,ht,_,fy,fun _ h ↦ he _ (List.mem_append_right _ h)⟩⟩

theorem singleBand {C : Chain D w l true} (h : C.Trimmed) (i : Fin l) :
    Band D w (C.cluster i).part (C.cluster i).I (C.cluster i).O := by
  let c := C.cluster i
  obtain ⟨P,e,f,hh⟩ := c.link _ _ Subset.rfl Subset.rfl (c.size.1.trans c.size.2.symm)
  refine ⟨c.size,c.apart,?_,?_,c.valid,?_,?_⟩
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show v ∈ P.starts from e.symm ▸ hv)
    exact hh.1 ⟨j,start_mem_verts _⟩
  · intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show v ∈ P.ends from f.symm ▸ hv)
    exact hh.1 ⟨j,finish_mem_verts _⟩
  · intro X hx Y hy he
    obtain ⟨Q,eq₁,eq₂,hh⟩ := c.link _ _ hx hy he
    exact ⟨_,fun _ h ↦ hh.2 (linkEdges _ h),by simpa only [eq₁,eq₂] using linkage Q⟩
  intro v hv
  obtain ⟨p,⟨hi,ho,he,_⟩,hp⟩ := h.1 i v hv
  exact reachPath hi ho he hp

theorem across (a : Access D L I H) (b : Access D M H J)
    (l : ∀ v ∈ H, v ∈ L.nodes) (r : ∀ v ∈ H, v ∈ M.nodes) :
    Access D (L.join M) I J := by
  intro v hv
  rcases hv with hv|hv
  · obtain ⟨⟨i,hi,x,hx,ex⟩,⟨j,hj,y,hy,ey⟩⟩ := a v hv
    obtain ⟨k,hk,z,hz,ez⟩ := (b j (r _ hj)).2
    refine ⟨⟨_,hi,_,hx,fun _ h ↦ Or.inl (ex _ h)⟩,
      ⟨_,hk,y ++ z,(follows_append _ _).mpr ⟨_,hy,hz⟩,?_⟩⟩
    exact fun _ h ↦ (List.mem_append.mp h).imp (ey _) (ez _)
  obtain ⟨⟨i,hi,x,hx,ex⟩,⟨j,hj,y,hy,ey⟩⟩ := b v hv
  obtain ⟨k,hk,z,hz,ez⟩ := (a i (l _ hi)).1
  refine ⟨⟨_,hk,z ++ x,(follows_append _ _).mpr ⟨_,hz,hx⟩,?_⟩,
    ⟨_,hj,_,hy,fun _ h ↦ Or.inr (ey _ h)⟩⟩
  exact fun _ h ↦ (List.mem_append.mp h).imp (ez _) (ex _)

theorem Gap.band (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O) :
    Band D w N I O := by
  refine ⟨⟨a.size.1,b.size.2⟩,disjoint_left.mpr fun v h k ↦
    Set.disjoint_left.mp s.apart (a.inp _ h) (b.out _ k),?_,?_,?_,?_,?_⟩
  · rw [s.nodes];exact fun _ h ↦ Or.inl (Or.inl (a.inp _ h))
  · rw [s.nodes];exact fun _ h ↦ Or.inr (b.out _ h)
  · intro e he
    rw [s.edges] at he
    rw [s.nodes]
    rcases he with (h|h)|h
    · exact (a.valid _ h).imp (fun hv ↦ Or.inl (Or.inl hv)) (fun hv ↦ Or.inl (Or.inl hv))
    · exact (trackValid _ _ h).imp (fun hv ↦ Or.inl (Or.inr hv)) (fun hv ↦ Or.inl (Or.inr hv))
    exact (b.valid _ h).imp Or.inr Or.inr
  · intro X hx Y hy he
    obtain ⟨A,hA⟩ : ∃ A, Pick A H X.card :=
      exists_subset_card_eq ((card_le_card hx).trans (a.size.1.trans a.size.2.symm).le)
    obtain ⟨B,hB,_,_,e⟩ := s.next a b D.gain hA
    obtain ⟨x,xx⟩ := a.link.can D.gain hx hA.1 hA.2.symm
    obtain ⟨y,yy⟩ := b.link.can D.gain hB.1 hy (hB.2.trans he)
    obtain ⟨T,ht,q,_⟩ := e _ _ _ _ (fun _ h ↦ b.out _ (hy h)) xx yy
    exact ⟨_,ht,q⟩
  have mid : Access D (track s.P) H J := by
    simp only [← s.left,← s.right]
    rintro v ⟨i,hv⟩
    exact reachPath (p := s.P.path i) (I := s.P.starts) (O := s.P.ends) (L := track s.P)
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (fun _ h ↦ ⟨i,h⟩) hv
  have eq : N = (L.join (track s.P)).join M := by
    cases N
    exact congrArg₂ Region.mk s.nodes s.edges
  rw [eq]
  refine across (across a.access mid a.out ?_) b.access ?_ b.inp
  · simp only [← s.left]
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,start_mem_verts _⟩
  simp only [← s.right]
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact Or.inr ⟨i,finish_mem_verts _⟩

end GroupOptimization.GroupConstrainedIP.Routing
