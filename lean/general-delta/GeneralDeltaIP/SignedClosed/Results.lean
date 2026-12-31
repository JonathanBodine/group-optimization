import GeneralDeltaChallenges.SignedCommon
import GeneralDeltaIP.SignedEars.Results

/-! # Restriction of a clique model to a path-closed part -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G : Net V} {D B L R : Set V} {x y : V} {b : ZMod 2}

theorem Closed.connected_inter (closed : Closed G D B)
    (conn : Connected G L) (sub : L ⊆ D) : Connected G (L ∩ B) := by
  rintro u ⟨hu,ub⟩ v ⟨hv,vb⟩
  obtain ⟨a,S,inside,path⟩ := conn u hu v hv
  exact ⟨a,S,Set.subset_inter inside (closed u ub v vb a S path (inside.trans sub)),path⟩

/-- Join the two points of the closed part through the prescribed edge.
The branch paths are disjoint, so the concatenation is simple. -/
theorem Closed.link (closed : Closed G D B)
    (left : Connected G L) (right : Connected G R) (apart : Disjoint L R)
    (ld : L ⊆ D) (rd : R ⊆ D) (lb : (L ∩ B).Nonempty) (rb : (R ∩ B).Nonempty)
    (hx : x ∈ L) (hy : y ∈ R) (edge : G.adj x y b) : x ∈ B ∧ y ∈ B := by
  obtain ⟨u,hu,ub⟩ := lb
  obtain ⟨v,hv,vb⟩ := rb
  obtain ⟨a,S,sl,p⟩ := left u hu x hx
  obtain ⟨c,T,tr,q⟩ := right y hy v hv
  have away : x ∉ T := fun h ↦ Set.disjoint_left.mp apart hx (tr h)
  have meet : S ∩ insert x T ⊆ {x} := by
    rintro z ⟨hz,e|ht⟩
    · exact e
    exact (Set.disjoint_left.mp apart (sl hz) (tr ht)).elim
  have path := p.merge (Path.step edge away q) meet
  have sub := closed u ub v vb _ _ path (Set.union_subset (sl.trans ld)
    (Set.insert_subset_iff.mpr ⟨ld hx,tr.trans rd⟩))
  exact ⟨sub (.inl p.right),sub (.inr (.inr q.left))⟩

theorem closedModel : ClosedModel := by
  intro V I G C D B full closed sub hit
  obtain ⟨_,apart,conn,links⟩ := full
  refine ⟨hit,fun _ _ ne ↦ (apart ne).mono Set.inter_subset_left Set.inter_subset_left,
    fun i ↦ closed.connected_inter (conn i) (sub i),?_⟩
  intro i j ne
  obtain ⟨b,x,hx,y,hy,edge⟩ := links i j ne
  obtain ⟨xb,yb⟩ := closed.link (conn i) (conn j) (apart ne) (sub i) (sub j)
    (hit i) (hit j) hx hy edge
  exact ⟨b,x,⟨hx,xb⟩,y,⟨hy,yb⟩,edge⟩

end GroupOptimization.GeneralDeltaIP.Signed
