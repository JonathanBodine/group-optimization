import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph

section

variable (H : PortGraph V E R G)

private theorem walkDigraph_aux_filter (w : List (Node E R)) :
    (H.directed w).filterMap walkDigraph_aux_erase = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold directed at *
    by_cases h : IsEnd x <;> simp only [List.flatMap_cons, h, ite_true, ite_false, List.cons_append, List.nil_append, List.filterMap_cons, walkDigraph_aux_erase, ih]

private theorem walkDigraph_aux_chain (x : Node E R) (L : List (Node E R)) (f : R)
    (last : (x :: L).getLast? = some (leaf f))
    (ch : (x :: L).IsChain (fun a z ↦ H.Turn a (mate z))) :
    (H.directed (x :: L)).IsChain H.Arc ∧
    (H.directed (x :: L)).getLast? = some (.inl (leaf f)) := by
  induction L generalizing x with
  | nil =>
    have ex : x = leaf f := Option.some.inj last
    have ne : ¬ IsEnd x := fun hx ↦ hx ⟨f,ex.symm⟩
    subst x
    simp [directed,ne]
  | cons y L ih =>
    obtain ⟨⟨hx,hy,ev,es⟩,tail⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨ht,hl⟩ := ih y (by simpa only [List.getLast?_cons_cons] using last) tail
    have eq : H.directed (x :: y :: L) =
        .inl x :: .inr (H.vertex x,-H.sign x) :: H.directed (y :: L) := by
      simp [directed,hx]
    rw [eq, List.isChain_cons_cons]
    refine ⟨⟨(walkDigraph_aux_out H x _).mpr ⟨hx,rfl⟩, ht.cons ?_⟩, ?_⟩
    · have head : (H.directed (y :: L)).head? = some (.inl y) := by
        by_cases h : IsEnd y <;> simp [directed,h]
      rw [head]
      intro u hu
      cases Option.some.inj hu
      exact (walkDigraph_aux_in H y _).mpr ⟨hy,by rw [ev,es,neg_neg]⟩
    · cases e : H.directed (y :: L) with
      | nil => rw [e] at hl; contradiction
      | cons a l => rw [e] at hl; simpa only [List.getLast?_cons_cons] using hl

private theorem walkDigraph_aux_decode (x : Node E R) (L : List (WalkVertex V E R)) (f : R)
    (last : (Sum.inl x :: L).getLast? = some (.inl (leaf f)))
    (ch : (Sum.inl x :: L).IsChain H.Arc) :
    ∃ l, (x :: l).getLast? = some (leaf f) ∧
      (x :: l).IsChain (fun a z ↦ H.Turn a (mate z)) ∧
      H.directed (x :: l) = .inl x :: L := by
  match L with
  | [] =>
    have ex : x = leaf f := Sum.inl.inj (Option.some.inj last)
    have ne : ¬ IsEnd x := fun hx ↦ hx ⟨f,ex.symm⟩
    exact ⟨[],congrArg some ex,by simp,by simp [directed,ne]⟩
  | v :: L =>
    obtain ⟨ha,hc⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨hx,rfl⟩ := (walkDigraph_aux_out H _ _).mp ha
    cases L with
    | nil => simp at last
    | cons u T =>
      obtain ⟨hb,ht⟩ := List.isChain_cons_cons.mp hc
      cases u with
      | inr s => rcases hb with ⟨a,_,_,⟨h,_⟩ | ⟨_,h⟩⟩ <;> contradiction
      | inl y =>
        obtain ⟨hy,he⟩ := (walkDigraph_aux_in H _ _).mp hb
        obtain ⟨ev,es⟩ := Prod.mk.inj (Sum.inr.inj he)
        obtain ⟨l,hl,chain,eq⟩ := walkDigraph_aux_decode y T f
          (by simpa only [List.getLast?_cons_cons] using last) ht
        refine ⟨y :: l, by simpa only [List.getLast?_cons_cons] using hl,
          List.isChain_cons_cons.mpr ⟨⟨hx,hy,ev,by rw [← es,neg_neg]⟩,chain⟩, ?_⟩
        unfold directed at *
        rw [List.flatMap_cons,ite_eq_left hx,eq]
        rfl
termination_by L.length

end

/-- Lemma I.1 (The walk digraph). The incident arcs are forced at object nodes.
Mate-reversal preserves walks, and the source-to-sink walks correspond bijectively
to port walks, respecting traversals, visits, turns and reversal. Deletion gives
induced digraphs, and reachability of both nodes allows continuation to a sink. -/
theorem walkDigraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) :
    -- (a) Outgoing and incoming arcs, sources, leaves and bipartition.
    (∀ x, IsEnd x → ∀ ν, H.Arc (.inl x) ν ↔ ν = .inr (H.vertex x, -H.sign x)) ∧
    (∀ y ν, H.Arc ν (.inl y) ↔
      IsEnd (mate y) ∧ ν = .inr (H.vertex (mate y), H.sign (mate y))) ∧
    (∀ ν, Sink ν → ∀ ν', ¬ H.Arc ν ν') ∧
    (∀ ν, Source ν → ∀ ν', ¬ H.Arc ν' ν) ∧
    (∀ ν ν', H.Arc ν ν' → (∃ x s, ν = .inl x ∧ ν' = .inr s) ∨
      (∃ x s, ν = .inr s ∧ ν' = .inl x)) ∧
    -- (b) Mate-reversal.
    (∀ ν ν', H.Arc ν ν' ↔ H.Arc (starVertex ν') (starVertex ν)) ∧
    (∀ π, H.Walk π → H.Walk (reverseWalk π)) ∧
    (∀ π, H.SourceSink π → H.SourceSink (reverseWalk π)) ∧
    -- (c) Correspondence and preservation of occurrences.
    Set.BijOn H.directed {w | H.PortWalk w} {π | H.SourceSink π} ∧
    (∀ w, H.PortWalk w →
      (∀ o, Traverses w o ↔ ∃ x ∈ nodes (H.directed w), x.1 = o) ∧
      (∀ v, (∃ x ∈ w, IsEnd x ∧ H.vertex x = v) ↔ v ∈ visited (H.directed w)) ∧
      (∀ x y, H.Transition x y → (Turns w x y ↔ H.TurnsAt (H.directed w) x y)) ∧
      H.PortWalk (w.reverse.map mate) ∧
      H.directed (w.reverse.map mate) = reverseWalk (H.directed w)) ∧
    -- (d) Objects and vertices deleted from the walk digraph.
    (∀ O ν ν', H.arcAfter O ν ν' ↔ H.Arc ν ν' ∧ Retained O ∅ ν ∧ Retained O ∅ ν') ∧
    (∀ X ν ν', H.arcAfter (H.atVertices X) ν ν' ↔
      H.Arc ν ν' ∧ Retained (H.atVertices X) X ν ∧ Retained (H.atVertices X) X ν') ∧
    -- (e) Reachability and extension of initial segments.
    (∀ w, H.PortWalk w →
      (∀ o, Traverses w o → ∀ b, H.Reachable (.inl (o, b))) ∧
      (∀ x y, H.Transition x y → Turns w x y →
        H.Reachable (.inl x) ∧ H.Reachable (.inl y))) ∧
    (∀ o, (∀ b, H.Reachable (.inl (o, b))) →
      ∀ π, H.Walk π → FromSource π → (∃ b, π.getLast? = some (.inl (o, b))) →
        ∃ π', H.SourceSink π' ∧ π <+: π') := by
  have out := walkDigraph_aux_out H
  have inc := walkDigraph_aux_in H
  have rev (π) (p : H.Walk π) : H.Walk (reverseWalk π) := by
    refine ⟨by simpa [reverseWalk] using p.1, ?_⟩
    rw [reverseWalk,List.isChain_map,List.isChain_reverse]
    exact p.2.imp fun a b h ↦ walkDigraph_aux_arc H a b h
  have ss (π) (p : H.SourceSink π) : H.SourceSink (reverseWalk π) := by
    rcases p with ⟨p,⟨_,⟨f,rfl⟩,hf⟩,_,⟨g,rfl⟩,hg⟩
    exact ⟨rev _ p,⟨_,⟨g,rfl⟩,by simp [reverseWalk,hg,starVertex]⟩,
      _,⟨f,rfl⟩,by simp [reverseWalk,hf,starVertex,walkDigraph_aux_mate]⟩
  have bij : Set.BijOn H.directed {w | H.PortWalk w} {π | H.SourceSink π} := by
    refine ⟨?_,(Function.LeftInverse.injective
      (show Function.LeftInverse (List.filterMap walkDigraph_aux_erase) H.directed from
        walkDigraph_aux_filter H)).injOn,?_⟩
    · rintro w ⟨⟨f,hf⟩,⟨g,hg⟩,ch⟩
      obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hf
      obtain ⟨chain,last⟩ := walkDigraph_aux_chain H _ L g hg ch
      refine ⟨⟨fun h ↦ by rw [h] at last; contradiction,chain⟩,
        ⟨_,⟨f,rfl⟩,?_⟩,_,⟨g,rfl⟩,last⟩
      by_cases he : IsEnd (mate (leaf f) : Node E R) <;> simp [directed,he]
    · rintro π ⟨⟨_,ch⟩,⟨_,⟨f,rfl⟩,hf⟩,_,⟨g,rfl⟩,hg⟩
      obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hf
      obtain ⟨l,hl,hc,eq⟩ := walkDigraph_aux_decode H _ L g hg ch
      exact ⟨_,⟨⟨f,rfl⟩,⟨g,hl⟩,hc⟩,eq⟩
  have occurs (w) (x : Node E R) : Sum.inl x ∈ H.directed w ↔ x ∈ w := by
    simp only [directed,List.mem_flatMap]
    constructor
    · rintro ⟨z,hz,h⟩
      split at h <;> simp at h <;> exact h.symm ▸ hz
    · exact fun h ↦ ⟨x,h,by split <;> simp⟩
  have turn (w) (x y : Node E R) (hx : IsEnd x) :
      [x,mate y] <:+: w ↔
        [.inl x,.inr (H.vertex x,-H.sign x),.inl (mate y)] <:+: H.directed w := by
    constructor
    · intro h
      have hh : H.directed [x,mate y] <:+: H.directed w := h.flatMap _
      apply List.IsInfix.trans _ hh
      apply List.IsPrefix.isInfix
      by_cases hy : IsEnd (mate y) <;> simp [directed,hx,hy]
    · intro h
      have hh := h.filterMap walkDigraph_aux_erase
      rw [walkDigraph_aux_filter] at hh
      exact hh
  have after (O : Set (Object E R)) (X : Set V) (sub : H.atVertices X ⊆ O) (v w) :
      H.arcAfter O v w ↔ H.Arc v w ∧ Retained O X v ∧ Retained O X w := by
    constructor
    · rintro ⟨x,hx,hno,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨⟨x,hx,by simp,Or.inl ⟨rfl,rfl⟩⟩,hno,fun h ↦ hno (sub ⟨x.2,hx,h⟩)⟩
      · exact ⟨⟨x,hx,by simp,Or.inr ⟨rfl,rfl⟩⟩,fun h ↦ hno (sub ⟨x.2,hx,h⟩),hno⟩
    · rintro ⟨⟨x,hx,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,hv,hw⟩
      · exact ⟨x,hx,hv,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨x,hx,hw,Or.inr ⟨rfl,rfl⟩⟩
  have reaches (π) (p : H.SourceSink π) (v) (hv : v ∈ π) : H.Reachable v := by
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hv
    rw [show a ++ v :: b = a ++ [v] ++ b by simp] at p
    refine ⟨a ++ [v], ⟨by simp,p.1.2.left_of_append⟩,?_,by simp⟩
    obtain ⟨s,hs,he⟩ := p.2.1
    exact ⟨s,hs,by rwa [List.head?_append_of_ne_nil _ (by simp)] at he⟩
  have both (w) (hw : H.PortWalk w) (x) (hx : x ∈ w) :
      H.Reachable (.inl x) ∧ H.Reachable (.inl (mate x)) := by
    have p := bij.mapsTo hw
    have hv := (occurs w x).mpr hx
    exact ⟨reaches _ p _ hv,reaches _ (ss _ p) _
      (List.mem_map.mpr ⟨_,List.mem_reverse.mpr hv,rfl⟩)⟩
  refine ⟨fun x hx v ↦ by simp only [out,hx,true_and],inc,?_,?_,?_,?_,rev,ss,bij,?_,
    fun O ↦ after O ∅ (by rintro _ ⟨b,_,h⟩; exact False.elim h),
    fun X ↦ after _ X Set.Subset.rfl,?_,?_⟩
  · rintro _ ⟨f,rfl⟩ v h
    exact ((out _ _).mp h).1 ⟨f,rfl⟩
  · rintro _ ⟨f,rfl⟩ v h
    have he := ((inc _ _).mp h).1
    rw [walkDigraph_aux_mate] at he
    exact he ⟨f,rfl⟩
  · rintro _ _ ⟨x,_,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨_,_,rfl,rfl⟩
    · exact Or.inr ⟨_,_,rfl,rfl⟩
  · intro v w
    refine ⟨walkDigraph_aux_arc H v w,fun h ↦ ?_⟩
    simpa only [walkDigraph_aux_star] using walkDigraph_aux_arc H _ _ h
  · intro w hw
    obtain ⟨l,hl,eq⟩ := bij.surjOn (ss _ (bij.mapsTo hw))
    have el : l = w.reverse.map mate := by
      rw [← walkDigraph_aux_filter H l,eq,reverseWalk,List.filterMap_map]
      have comm : walkDigraph_aux_erase ∘ (starVertex (V := V) (E := E) (R := R)) =
          fun v ↦ (walkDigraph_aux_erase v).map mate := by funext v; cases v <;> rfl
      rw [comm, ← List.map_filterMap,List.filterMap_reverse,walkDigraph_aux_filter]
    subst l
    refine ⟨fun o ↦ by simp only [Traverses,nodes,Set.mem_ofPred_eq,occurs],?_,
      fun x y h ↦ or_congr (turn w x y h.1.1) (turn w y x h.1.2.1),hl,eq⟩
    intro v
    constructor
    · rintro ⟨x,hx,he,rfl⟩
      exact ⟨-H.sign x,List.mem_flatMap.mpr ⟨x,hx,by simp [he]⟩⟩
    · rintro ⟨s,hs⟩
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hs
      split at h
      · simp at h
        exact ⟨x,hx,by assumption,h.1.symm⟩
      · simp at h
  · intro w hw
    constructor
    · rintro _ ⟨⟨o,b⟩,h,rfl⟩ d
      obtain ⟨u,v⟩ := both w hw _ h
      cases b <;> cases d <;> first | exact u | exact v
    · rintro x y _ (h|h)
      · have h₁ := (both w hw x (h.subset (by simp))).1
        have h₂ := (both w hw (mate y) (h.subset (by simp))).2
        exact ⟨h₁,by rwa [walkDigraph_aux_mate] at h₂⟩
      · have h₁ := (both w hw y (h.subset (by simp))).1
        have h₂ := (both w hw (mate x) (h.subset (by simp))).2
        exact ⟨by rwa [walkDigraph_aux_mate] at h₂,h₁⟩
  · rintro o ho π hp hs ⟨b,hb⟩
    obtain ⟨τ,ht,⟨_,⟨f,rfl⟩,hf⟩,he⟩ := ho (!b)
    have start : (reverseWalk τ).head? = some (.inl (o,b)) := by
      simp [reverseWalk,he,starVertex,mate]
    have last : (reverseWalk τ).getLast? = some (.inl (leaf f)) := by
      simp [reverseWalk,hf,starVertex,walkDigraph_aux_mate]
    have ch := (rev _ ht).2
    obtain ⟨u,eu⟩ := List.head?_eq_some_iff.mp start
    rw [eu] at ch last
    obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hb
    refine ⟨(a ++ [.inl (o,b)]) ++ u, ⟨⟨by simp,hp.2.append_overlap (l₁ := a) (l₂ := [.inl (o,b)]) (l₃ := u) ch
      (by simp)⟩,?_,_,⟨f,rfl⟩,?_⟩,⟨u,rfl⟩⟩
    · obtain ⟨v,hv,eq⟩ := hs
      exact ⟨v,hv,by rw [List.head?_append_of_ne_nil _ (by simp),eq]⟩
    · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
      exact last

end GroupOptimization.DeltaModularIP.Cut
end
