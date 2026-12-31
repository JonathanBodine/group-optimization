import GeneralDeltaChallenges.SignedBranches
import GeneralDeltaIP.SignedEars.Results
import GeneralDeltaIP.SignedColor.Results

/-! # Rooting a zero clique model by joining twin branches -/

namespace GroupOptimization.GeneralDeltaIP.Signed

variable {V : Type} {G : Net V} {x y : V} {b : ZMod 2} {A B S : Set V}
  {w : Cost V} {d : ℕ}

theorem Trip.clean_gain (h : Trip G.clean w x y b S d) : b = 0 := by
  induction h with
  | nil => rfl
  | step adj _ _ ih => rw [adj.2,ih,add_zero]

theorem Path.clean_gain (h : Path G.clean x y b S) : b = 0 := Trip.clean_gain h

theorem Connected.join (a : Connected G A) (b : Connected G B) {c : ZMod 2}
    (h : Joins G A B c) : Connected G (A ∪ B) := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  have step : Joined G (A ∪ B) u v := Joined.single edge (.inl hu) (.inr hv)
  have fromU (z) (hz : z ∈ A ∪ B) : Joined G (A ∪ B) u z := by
    rcases hz with left | right
    · exact (a u hu z left).mono Set.subset_union_left
    exact step.trans ((b v hv z right).mono Set.subset_union_right)
  exact fun x hx y hy ↦ (fromU x hx).symm.trans (fromU y hy)

/-- The two halves are disjoint, so paths in the halves concatenate
across the specified clean edge without repeating vertices. -/
private theorem across {u v : V} (dis : Disjoint A B)
    (left : Joined G.clean A x u) (right : Joined G.clean B v y) (edge : G.adj u v 0) :
    ∃ S, Path G x y 0 S ∧ S ⊆ A ∪ B ∧ u ∈ S := by
  obtain ⟨a,L,subL,p⟩ := left
  obtain ⟨b,R,subR,q⟩ := right
  have away : u ∉ R := fun h ↦ Set.disjoint_left.mp dis (subL p.right) (subR h)
  have tail := Path.step (show G.clean.adj u v 0 from ⟨edge,rfl⟩) away q
  have full := p.merge tail (by
    rintro z ⟨hz,hz'⟩
    rcases hz' with eq | mem
    · exact eq
    exact (Set.disjoint_left.mp dis (subL hz) (subR mem)).elim)
  rw [full.clean_gain] at full
  refine ⟨_,full.sub (fun _ _ _ e ↦ e.1),?_,.inl p.right⟩
  exact Set.union_subset (subL.trans Set.subset_union_left)
    (Set.insert_subset_iff.mpr ⟨.inl (subL p.right),subR.trans Set.subset_union_right⟩)

theorem twinBranches : TwinBranches := by
  intro V I G B h
  have twin (i : I) : Joins G (B (i,false)) (B (i,true)) 0 := h.link _ _ (by simp)
  unfold Joins at twin
  choose r hr s hs edge using twin
  refine ⟨r,⟨⟨fun i ↦ ⟨r i,.inl (hr i)⟩,?_,?_,?_⟩,fun i ↦ .inl (hr i),?_⟩⟩
  · intro i j ne
    have dis (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) :=
      h.apart (fun eq ↦ ne (congrArg Prod.fst eq))
    exact Disjoint.sup_left (Disjoint.sup_right (dis _ _) (dis _ _))
      (Disjoint.sup_right (dis _ _) (dis _ _))
  · intro i
    exact (h.tree _).join (h.tree _) (c := 0) ⟨_,hr i,_,hs i,edge i,rfl⟩
  · intro i j ne
    obtain ⟨x,hx,y,hy,adj⟩ := h.link (i,false) (j,false) (by simp [ne])
    exact ⟨x,.inl hx,y,.inl hy,adj⟩
  · intro i j l ij _ _
    obtain ⟨z,hz,x,hx,first⟩ := h.link (j,false) (i,false) (by simp [Ne.symm ij])
    obtain ⟨y,hy,t,ht,last⟩ := h.link (i,true) (l,false) (by simp)
    obtain ⟨S,path,sub,root⟩ := across (h.apart (by simp))
      (h.tree _ _ hx _ (hr i)) (h.tree _ _ (hs i) _ hy) (edge i)
    exact ⟨x,y,S,path,sub,root,⟨z,.inl hz,first⟩,⟨t,.inl ht,last⟩⟩

end GroupOptimization.GeneralDeltaIP.Signed
