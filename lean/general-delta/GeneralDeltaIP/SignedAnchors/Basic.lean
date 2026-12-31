import GeneralDeltaChallenges.SignedEars
import GeneralDeltaIP.SignedPaths.Results

/-! # Extending disjoint routes by paths into the old vertex set -/

namespace GroupOptimization.GeneralDeltaIP.Signed.EarExtension

variable {V : Type} {G : Net V} {T B S L R : Set V} {x y u v : V} {a b c : ZMod 2}

/-- The conclusion of anchoring for one ordered pair. -/
def Paired (G : Net V) (T D : Set V) (x y : V) : Prop :=
  ∃ (u v : V) (a b : ZMod 2) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ D ∧ R ⊆ D ∧ Disjoint L R

theorem Paired.symm (h : Paired G T B x y) : Paired G T B y x := by
  obtain ⟨u,v,a,b,L,R,hu,hv,p,q,l,r,d⟩ := h
  exact ⟨v,u,b,a,R,L,hv,hu,q,p,r,l,d.symm⟩

/-- Each incoming path meets the old set only at its last vertex.
Disjoint paths there can therefore be used unchanged. -/
theorem via (anchor : Anchored G T B) (hu : u ∈ B) (hv : v ∈ B)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ B ∪ S) (r : R ⊆ B ∪ S) (d : Disjoint L R)
    (left : L ∩ B ⊆ {u}) (right : R ∩ B ⊆ {v}) :
    Paired G T (B ∪ S) x y := by
  have ne : u ≠ v := fun eq ↦ Set.disjoint_left.mp d (eq ▸ p.right) q.right
  obtain ⟨s,t,i,j,A,C,hs,ht,f,g,aa,cc,ac⟩ := anchor u hu v hv ne
  have la : L ∩ A ⊆ {u} := fun _ h ↦ left ⟨h.1, aa h.2⟩
  have rc : R ∩ C ⊆ {v} := fun _ h ↦ right ⟨h.1, cc h.2⟩
  refine ⟨s,t,_,_,_,_,hs,ht,p.merge f la,q.merge g rc,Set.union_subset l
    (aa.trans Set.subset_union_left),Set.union_subset r (cc.trans Set.subset_union_left),?_⟩
  rw [Set.disjoint_left] at ac d ⊢
  rintro i (il | ia) (ir | ic)
  · exact d il ir
  · have eq : i = u := left ⟨il, cc ic⟩
    exact ac f.left (eq ▸ ic)
  · have eq : i = v := right ⟨ir, aa ia⟩
    exact ac (eq ▸ ia) g.left
  · exact ac ia ic

/-- Two disjoint subpaths of the ear ending at opposite old vertices. -/
theorem along (anchor : Anchored G T B) (ear : Ear G B u v c S)
    (p : Path G x u a L) (q : Path G y v b R)
    (l : L ⊆ S) (r : R ⊆ S) (d : Disjoint L R) : Paired G T (B ∪ S) x y := by
  obtain ⟨_,hu,hv,_,ends⟩ := ear
  apply via anchor hu hv p q (l.trans Set.subset_union_right)
    (r.trans Set.subset_union_right) d
  · intro i hi
    rcases ends ⟨l hi.1,hi.2⟩ with eq | eq
    · exact eq
    · have e : i = v := eq
      exact False.elim (Set.disjoint_left.mp d (e ▸ hi.1) q.right)
  · intro i hi
    rcases ends ⟨r hi.1,hi.2⟩ with eq | eq
    · exact False.elim (Set.disjoint_left.mp d p.right (eq ▸ hi.1))
    · exact eq

end GroupOptimization.GeneralDeltaIP.Signed.EarExtension
