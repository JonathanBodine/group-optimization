import GeneralDeltaChallenges.SignedThin
import GeneralDeltaIP.SignedTwins.Results

/-! # Reserving primary crossings for odd edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed.Thinning

open scoped Classical

variable {I V : Type} {G : Net V} {B : I × Bool → Set V}

def extend (B : I × Bool → Set V) (i : I) := B (i,false) ∪ B (i,true)

def primary (B : I × Bool → Set V) (x y : V) :=
  ∃ i j, i ≠ j ∧ x ∈ B (i,false) ∧ y ∈ B (j,false)

theorem primary.swap {x y : V} (h : primary B x y) : primary B y x := by
  obtain ⟨i,j,d,hx,hy⟩ := h
  exact ⟨j,i,d.symm,hy,hx⟩

def thin (G : Net V) (B : I × Bool → Set V) : Net V where
  adj x y b := G.adj x y b ∧ b = if primary B x y then 1 else 0
  ne := fun _ _ _ h ↦ G.ne h.1
  symm := by
    intro x y b h
    have eq : primary B y x ↔ primary B x y := ⟨primary.swap,primary.swap⟩
    exact ⟨G.symm h.1,by rw [eq,h.2]⟩

theorem apart (m : Model G B) : Pairwise (fun i j ↦ Disjoint (extend B i) (extend B j)) := by
  intro i j ne
  have dis (a b : Bool) : Disjoint (B (i,a)) (B (j,b)) :=
    m.apart (fun eq ↦ ne (congrArg Prod.fst eq))
  exact Disjoint.sup_left (Disjoint.sup_right (dis _ _) (dis _ _))
    (Disjoint.sup_right (dis _ _) (dis _ _))

theorem internal (m : Model G B) {i : I} {x y : V}
    (hx : x ∈ extend B i) (hy : y ∈ extend B i) : ¬ primary B x y := by
  rintro ⟨j,l,ne,hj,hl⟩
  have ji : j = i := by
    by_contra diff
    exact Set.disjoint_left.mp (apart m diff) (.inl hj) hx
  exact Set.disjoint_left.mp (apart m (show i ≠ l by rwa [← ji])) hy (.inl hl)

theorem model (m : Model G B) : Model (thin G B) (extend B) := by
  refine ⟨fun i ↦ (m.active (i,false)).mono Set.subset_union_left,apart m,?_,?_⟩
  · intro i
    obtain ⟨u,hu,v,hv,e⟩ := m.link (i,false) (i,true) (by simp)
    have conn : Connected G.clean (extend B i) :=
      (m.tree _).join (m.tree _) (c := 0) ⟨u,hu,v,hv,e,rfl⟩
    intro x hx y hy
    obtain ⟨b,S,sub,path⟩ := conn x hx y hy
    refine ⟨b,S,sub,path.transfer ?_⟩
    intro s hs t ht c edge
    exact ⟨⟨edge.1,edge.2.trans (ite_eq_right (internal m (sub hs) (sub ht))).symm⟩,edge.2⟩
  intro i j ne
  obtain ⟨x,hx,y,hy,e⟩ := m.link (i,true) (j,true) (by simp [ne])
  refine ⟨x,.inr hx,y,.inr hy,e,(ite_eq_right ?_).symm⟩
  rintro ⟨l,_,_,hl,_⟩
  exact Set.disjoint_left.mp (m.apart (show (i,true) ≠ (l,false) by simp)) hx hl

theorem room (m : Model G B) (i : I) : (extend B i).Nontrivial := by
  obtain ⟨x,hx,y,hy,e⟩ := m.link (i,false) (i,true) (by simp)
  exact ⟨x,.inl hx,y,.inr hy,G.ne e⟩

theorem odd {i j : I} (diff : i ≠ j) (h : Joins G (B (i,false)) (B (j,false)) 1) :
    Joins (thin G B) (extend B i) (extend B j) 1 := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,.inl hx,y,.inl hy,e,(ite_eq_left (show primary B x y from ⟨i,j,diff,hx,hy⟩)).symm⟩

end GroupOptimization.GeneralDeltaIP.Signed.Thinning
