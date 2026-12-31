import GeneralDeltaChallenges.RuralArc
import GeneralDeltaIP.Torso.Results

/-! # Arcs through the interior and edges of the retained graph -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {A Z : Set V} {x y : V}

private theorem direct (adj : Adj a b H x y) : Arc a b H A Z x y ∅ := by
  refine ⟨Set.empty_subset _,?_,.inl ⟨rfl,adj⟩⟩
  intro _ _ _ h
  exact h.elim

private theorem single (x : V) : Tied a b H {x} := by
  rintro _ _ _ rfl _ rfl
  rfl

theorem extend : Extend := by
  rintro E V a b H A Z x y T ⟨sub,tied,⟨rfl,adj⟩|⟨⟨u,hu,ux⟩,v,hv,vy⟩⟩
  · rw [show insert y (∅ : Set V) = {y} by simp]
    exact ⟨direct adj.flip,(single y).adjoin (Set.mem_singleton y) adj.flip⟩
  exact ⟨⟨sub,tied,.inr ⟨⟨v,hv,vy⟩,u,hu,ux⟩⟩,
    (tied.adjoin hv vy).adjoin (Set.mem_insert_of_mem y hu) ux⟩

private theorem roadArc (road : (x,y) ∈ roads a b H A Z) :
    x ∈ Z ∧ y ∈ Z ∧ x ≠ y ∧ ∃ T, Arc a b H A Z x y T := by
  obtain ⟨hx,hy,ne,adj|⟨T,reg,tx,ty⟩⟩ := road
  · exact ⟨hx,hy,ne,∅,direct adj⟩
  exact ⟨hx,hy,ne,T,reg.inside,reg.tied,.inr ⟨tx.2,ty.2⟩⟩

theorem boundary : Boundary := by
  intro E V a b H A Z x y
  constructor
  · rintro ⟨⟨s,t⟩,road,join⟩
    change (s = x ∧ t = y) ∨ (s = y ∧ t = x) at join
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact roadArc road
    obtain ⟨hs,ht,ne,T,arc⟩ := roadArc road
    exact ⟨ht,hs,ne.symm,T,(extend _ _ _ _ _ _ _ _ arc).1⟩
  rintro ⟨hx,hy,ne,T,sub,tied,link⟩
  refine ⟨(x,y),⟨hx,hy,ne,?_⟩,.inl ⟨rfl,rfl⟩⟩
  rcases link with ⟨_,adj⟩|⟨⟨u,hu,ux⟩,v,hv,vy⟩
  · exact .inl adj
  obtain ⟨U,reg,inc⟩ := (maximal a b H A Z).1 T sub ⟨u,hu⟩ tied
  exact .inr ⟨U,reg,⟨hx,u,inc hu,ux⟩,hy,v,inc hv,vy⟩

theorem usable : Usable := by
  rintro E V _ a b H A Z _ four x _ ⟨v,hv,ne,adj⟩
  by_cases vz : v ∈ Z
  · exact ⟨v,vz,ne,∅,direct adj⟩
  obtain ⟨T,reg,inc⟩ := (maximal a b H A Z).1 {v}
    (Set.singleton_subset_iff.mpr ⟨hv,vz⟩) (Set.singleton_nonempty v) (single v)
  have many := four T reg.inside reg.live
  have hit : ∃ y ∈ fringe a b H (A \ T) T, y ≠ x := by
    by_contra! miss
    have sub : fringe a b H (A \ T) T ⊆ {x} := fun y hy ↦ miss y hy
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at le
    omega
  obtain ⟨y,⟨⟨hy,out⟩,u,hu,edge⟩,diff⟩ := hit
  have yz : y ∈ Z := by_contra fun h ↦ out (reg.full u hu y ⟨hy,h⟩ edge)
  exact ⟨y,yz,diff,T,reg.inside,reg.tied,
    .inr ⟨⟨v,inc (Set.mem_singleton v),adj.flip⟩,u,hu,edge⟩⟩

end GroupOptimization.GeneralDeltaIP.Rural
