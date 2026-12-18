import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Join

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

structure Band (D : GainMultidigraph V E G) (w : ℕ) (L : Region V E) (I O : Finset V) : Prop where
  size : I.card = w ∧ O.card = w
  disj : Disjoint I O
  inp : ∀ v ∈ I, v ∈ L.nodes
  out : ∀ v ∈ O, v ∈ L.nodes
  valid : L.Subgraph D
  link : Complete D L I O
  access : Access D L I O

structure Gap (D : GainMultidigraph V E G) (w : ℕ) (L M N : Region V E) (H J : Finset V) where
  P : ArcLinkage D w
  left : P.starts = H
  right : P.ends = J
  apart : Disjoint L.nodes M.nodes
  fromL : ∀ i, ∀ v ∈ (P.path i).toWalk.verts, v ∈ L.nodes → v = (P.path i).start
  toM : ∀ i, ∀ v ∈ (P.path i).toWalk.verts, v ∈ M.nodes → v = (P.path i).finish
  nodes : N.nodes = L.nodes ∪ (track P).nodes ∪ M.nodes
  edges : N.edges = L.edges ∪ (track P).edges ∪ M.edges

def Transfer (D : GainMultidigraph V E G) (L M N : Region V E) (g : E → G) (A B : Finset V) :=
  ∃ h, (∀ K : AddSubgroup G, (∀ e ∈ N.edges, g e ∈ K) → h ∈ K) ∧
    ∀ X Y x y, (∀ v ∈ Y, v ∈ M.nodes) → Route D L g X A x → Route D M g B Y y →
      Route D N g X Y (x+h+y)

theorem Gap.step (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O)
    (g : E → G) {k} (Q : ArcLinkage D k) {f : Fin k → Fin w}
    (hf : ∀ i, Q.path i = s.P.path (f i)) :
    Q.starts ⊆ H ∧ Q.ends ⊆ J ∧ Transfer D L M N g Q.starts Q.ends := by
  have ll : Q.starts ⊆ H := by
    rw [← s.left]
    rintro _ hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨f i,mem_univ _,by rw [hf]⟩
  have rr : Q.ends ⊆ J := by
    rw [← s.right]
    rintro _ hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨f i,mem_univ _,by rw [hf]⟩
  have ne : ∀ e ∈ Q.allArcs.toFinset, e ∈ N.edges := by
    intro e he
    obtain ⟨i,hi⟩ := linkEdges Q he
    rw [s.edges]
    exact Or.inl (Or.inr ⟨f i,by rwa [← hf]⟩)
  refine ⟨ll,rr,∑ e ∈ Q.allArcs.toFinset, g e,fun K h ↦ K.sum_mem (fun e he ↦ h e (ne _ he)),?_⟩
  rintro X Y x y yy ⟨S,ss,p,rfl⟩ ⟨T,tt,q,rfl⟩
  have fp {v} (hv : v ∈ footprint D Q.allArcs.toFinset Q.ends) : Q.UsesVertex v :=
    footprint_sub (trackValid Q) (fun _ ↦ linkEdges Q) (fun _ h ↦ by
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨i,finish_mem_verts _⟩) hv
  have ls {v} (hv : v ∈ footprint D S Q.starts) :=
    footprint_sub a.valid ss (fun _ h ↦ a.out _ (ll h)) hv
  obtain ⟨r,d,e⟩ := p.join (linkage Q) (by
    intro v hv hw
    obtain ⟨i,hi⟩ := fp hw
    exact mem_image.mpr ⟨i,mem_univ _,by rw [hf] at hi ⊢;exact (s.fromL _ _ hi (ls hv)).symm⟩)
  obtain ⟨u,d',_⟩ := r.join q (by
    intro v hv hw
    have vv := footprint_sub b.valid tt yy hw
    rw [e] at hv
    rcases mem_union.mp hv with h|h
    · exact (Set.disjoint_left.mp s.apart (ls h) vv).elim
    obtain ⟨i,hi⟩ := fp h
    exact mem_image.mpr ⟨i,mem_univ _,by rw [hf] at hi ⊢;exact (s.toM _ _ hi vv).symm⟩)
  refine ⟨_,?_,u,by rw [sum_union d',sum_union d]⟩
  intro e he
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp h with h|h
    · rw [s.edges];exact Or.inl (Or.inl (ss _ h))
    exact ne _ h
  rw [s.edges];exact Or.inr (tt _ h)

theorem Gap.prev (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O)
    (g : E → G) (h : Pick B J t) : ∃ A, Pick A H t ∧ Transfer D L M N g A B := by
  obtain ⟨Q,e,f,hf⟩ := back s.P (B := B) (s.right.symm ▸ h.1)
  obtain ⟨l,_,r⟩ := s.step a b g Q hf
  exact ⟨_,⟨l,Q.starts_card.trans h.2⟩,by rwa [e] at r⟩

theorem Gap.next (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O)
    (g : E → G) (h : Pick A H t) : ∃ B, Pick B J t ∧ Transfer D L M N g A B := by
  obtain ⟨Q,e,f,hf⟩ := front s.P (B := A) (s.left.symm ▸ h.1)
  obtain ⟨_,l,r⟩ := s.step a b g Q hf
  exact ⟨_,⟨l,Q.ends_card.trans h.2⟩,by rwa [e] at r⟩

end GroupOptimization.GroupConstrainedIP.Routing
