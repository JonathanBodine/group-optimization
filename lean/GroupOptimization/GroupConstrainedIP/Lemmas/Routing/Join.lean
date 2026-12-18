import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Stable

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} {D : GainMultidigraph V E G} {A B C : Finset V}
    {S T : Finset E} {L M N : Region V E} {w : ℕ}

def footprint (D : GainMultidigraph V E G) (T : Finset E) (B : Finset V) :=
  T.image D.tail ∪ B

private theorem merge {f : E → V} (a : Set.InjOn f S) (b : Set.InjOn f T)
    (d : Disjoint (S.image f) (T.image f)) : Set.InjOn f (↑(S ∪ T : Finset E)) := by
  intro i hi j hj e
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact a hi hj e
  · exact (disjoint_left.mp d (mem_image_of_mem _ hi) (mem_image.mpr ⟨j,hj,e.symm⟩)).elim
  · exact (disjoint_left.mp d (mem_image_of_mem _ hj) (mem_image.mpr ⟨i,hi,e⟩)).elim
  exact b hi hj e

theorem Flow.join (h : Flow D A B S) (k : Flow D B C T)
    (apart : ∀ v ∈ footprint D S B, v ∈ footprint D T C → v ∈ B) :
    Flow D A C (S ∪ T) ∧ Disjoint S T ∧
      footprint D (S ∪ T) C = footprint D S B ∪ footprint D T C := by
  have t (v) (hv : v ∈ S.image D.tail) (ht : v ∈ footprint D T C) : False :=
    disjoint_left.mp h.out hv (apart v (mem_union_left _ hv) ht)
  have r (v) (hv : v ∈ T.image D.head) (ht : v ∈ footprint D S B) : False := by
    apply disjoint_left.mp k.inp hv
    apply apart v ht
    rw [footprint,k.balanced]
    exact mem_union_left _ hv
  have de : Disjoint (S.image D.tail) (T.image D.tail) :=
    disjoint_left.mpr fun _ a b ↦ t _ a (mem_union_left _ b)
  have dh : Disjoint (S.image D.head) (T.image D.head) := by
    apply disjoint_left.mpr
    intro v hv hw
    exact r v hw (by rw [footprint,h.balanced];exact mem_union_left _ hv)
  have eq : footprint D (S ∪ T) C = footprint D S B ∪ footprint D T C := by
    simp only [footprint,image_union,k.balanced,union_assoc]
    ext v
    have := Finset.ext_iff.mp k.balanced v
    simp only [mem_union] at this ⊢
    tauto
  refine ⟨⟨merge h.tail k.tail de,merge h.head k.head dh,?_,?_,?_⟩,?_,eq⟩
  · rw [image_union]
    exact disjoint_union_left.mpr ⟨disjoint_left.mpr fun _ a b ↦ t _ a (mem_union_right _ b),k.out⟩
  · rw [image_union]
    refine disjoint_union_left.mpr ⟨h.inp,disjoint_left.mpr fun v a b ↦ r _ a ?_⟩
    rw [footprint,h.balanced]; exact mem_union_right _ b
  · change footprint D _ _ = _
    rw [eq,footprint,footprint,h.balanced,k.balanced,image_union]
    ext v
    have := Finset.ext_iff.mp h.balanced v
    simp only [mem_union] at this ⊢
    tauto
  exact disjoint_left.mpr fun i a b ↦ disjoint_left.mp de
    (mem_image_of_mem _ a) (mem_image_of_mem _ b)

theorem footprint_sub (valid : L.Subgraph D) (hs : ∀ e ∈ S, e ∈ L.edges)
    (hb : ∀ v ∈ B, v ∈ L.nodes) {v} (hv : v ∈ footprint D S B) : v ∈ L.nodes := by
  rcases mem_union.mp hv with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (valid _ (hs _ he)).1
  exact hb _ h

variable [AddCommGroup G]

theorem linkage (P : ArcLinkage D w) :
    Flow D P.starts P.ends P.allArcs.toFinset := by
  have tail (v) : v ∈ P.allArcs.toFinset.image D.tail ∪ P.ends ↔ P.UsesVertex v := by
    simp only [ArcLinkage.UsesVertex, walk_verts_eq,List.mem_append,List.mem_singleton,
      mem_union,ArcLinkage.ends,mem_image,mem_univ,true_and,List.mem_toFinset,ArcLinkage.mem_allArcs,
      List.mem_map,exists_or]
    grind
  have head (v) : v ∈ P.allArcs.toFinset.image D.head ∪ P.starts ↔ P.UsesVertex v := by
    simp only [ArcLinkage.UsesVertex,Walk.verts,List.mem_cons,mem_union,ArcLinkage.starts,mem_image,
      mem_univ,true_and,List.mem_toFinset,ArcLinkage.mem_allArcs,List.mem_map,exists_or]
    grind
  refine ⟨fun _ hi _ hj ↦ List.inj_on_of_nodup_map P.allArcs_src_nodup (List.mem_toFinset.mp hi)
      (List.mem_toFinset.mp hj),
    fun _ hi _ hj ↦ List.inj_on_of_nodup_map P.allArcs_dst_nodup (List.mem_toFinset.mp hi)
      (List.mem_toFinset.mp hj),?_,?_,Finset.ext fun v ↦ (tail v).trans (head v).symm⟩
  · apply disjoint_left.mpr
    intro v hv he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hv
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact P.tail_ne_finish (List.mem_toFinset.mp he') i hi.symm
  · apply disjoint_left.mpr
    intro v hv he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hv
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    obtain ⟨j,hj⟩ := ArcLinkage.mem_allArcs.mp (List.mem_toFinset.mp he')
    by_cases eq : i = j
    · subst j
      exact (List.nodup_cons.mp (P.path i).simple).1 (List.mem_map.mpr ⟨_,hj,hi.symm⟩)
    exact P.disjoint eq (start_mem_verts _) (hi.symm ▸ head_mem_verts _ hj)

theorem linkEdges (P : ArcLinkage D w) {e} (he : e ∈ P.allArcs.toFinset) :
    e ∈ (track P).edges := ArcLinkage.mem_allArcs.mp (List.mem_toFinset.mp he)

theorem trackValid (P : ArcLinkage D w) : (track P).Subgraph D := by
  rintro _ ⟨i,h⟩
  exact ⟨⟨i,tail_mem_verts _ h⟩,⟨i,head_mem_verts _ h⟩⟩

theorem back (P : ArcLinkage D w) (sub : B ⊆ P.ends) :
    ∃ Q : ArcLinkage D B.card, Q.ends = B ∧
      ∃ f : Fin B.card → Fin w, ∀ i, Q.path i = P.path (f i) := by
  let t := B.equivFin.symm
  choose f hf using fun i ↦ show ∃ j, (P.path j).finish = (t i).val from by
    obtain ⟨j,_,h⟩ := mem_image.mp (sub (t i).2)
    exact ⟨j,h⟩
  have inj : Function.Injective f := by
    intro i j e
    exact t.injective (Subtype.ext ((hf i).symm.trans ((congrArg (fun j ↦ (P.path j).finish) e).trans (hf j))))
  let Q : ArcLinkage D B.card :=
    ⟨fun i ↦ P.path (f i),fun _ _ h ↦ P.disjoint (inj.ne h)⟩
  refine ⟨Q,?_,f,fun _ ↦ rfl⟩
  change univ.image (fun i ↦ (P.path (f i)).finish) = _
  ext v
  simp only [mem_image,mem_univ,true_and,hf]
  constructor
  · rintro ⟨i,rfl⟩; exact (t i).2
  · intro hv
    obtain ⟨i,hi⟩ := t.surjective ⟨v,hv⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem front (P : ArcLinkage D w) (sub : B ⊆ P.starts) :
    ∃ Q : ArcLinkage D B.card, Q.starts = B ∧
      ∃ f : Fin B.card → Fin w, ∀ i, Q.path i = P.path (f i) := by
  let t := B.equivFin.symm
  choose f hf using fun i ↦ show ∃ j, (P.path j).start = (t i).val from by
    obtain ⟨j,_,h⟩ := mem_image.mp (sub (t i).2)
    exact ⟨j,h⟩
  have inj : Function.Injective f := by
    intro i j e
    exact t.injective (Subtype.ext ((hf i).symm.trans ((congrArg (fun j ↦ (P.path j).start) e).trans (hf j))))
  let Q : ArcLinkage D B.card :=
    ⟨fun i ↦ P.path (f i),fun _ _ h ↦ P.disjoint (inj.ne h)⟩
  refine ⟨Q,?_,f,fun _ ↦ rfl⟩
  change univ.image (fun i ↦ (P.path (f i)).start) = _
  ext v
  simp only [mem_image,mem_univ,true_and,hf]
  constructor
  · rintro ⟨i,rfl⟩; exact (t i).2
  · intro hv
    obtain ⟨i,hi⟩ := t.surjective ⟨v,hv⟩
    exact ⟨i,congrArg Subtype.val hi⟩

end GroupOptimization.GroupConstrainedIP.Routing
