import GeneralDeltaChallenges.RuralShort
import GeneralDeltaIP.RuralArc.Results

/-! # Shortening alternating connections to arcs with no interior rim visits -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

private theorem outgoing {E V : Type} {a b : E → V} {H : Set E} {S : Set V}
    (tied : Tied a b H S) (C : Set V) (hit : (S ∩ C).Nonempty) (miss : (S \ C).Nonempty) :
    ∃ x ∈ S ∩ C, ∃ y ∈ S \ C, Adj a b H x y := by
  obtain ⟨i,hi,ic⟩ := hit
  obtain ⟨j,hj,jc⟩ := miss
  by_contra no
  apply jc
  refine tied.closed C hi ic ?_ hj
  intro x hx xc y hy adj
  by_contra yc
  exact no ⟨x,⟨hx,xc⟩,y,⟨hy,yc⟩,adj⟩

theorem shorten : Shorten := by
  intro E V n a b H A p inj S sub tied i j k l alt hi hk hj hl
  let C := p '' Set.Ioo j l
  have mem (u) : p u ∈ C ↔ j < u ∧ u < l := inj.mem_set_image
  have hit : ((S ∩ Set.range p) ∩ C).Nonempty ∧ ((S ∩ Set.range p) \ C).Nonempty := by
    rcases alt with ⟨ij,jk,kl⟩ | ⟨ji,il,lk⟩
    · exact ⟨⟨p k,⟨hk,Set.mem_range_self _⟩,(mem k).mpr ⟨jk,kl⟩⟩,
        p i,⟨hi,Set.mem_range_self _⟩,fun h ↦ ij.not_ge ((mem i).mp h).1.le⟩
    exact ⟨⟨p i,⟨hi,Set.mem_range_self _⟩,(mem i).mpr ⟨ji,il⟩⟩,
      p k,⟨hk,Set.mem_range_self _⟩,fun h ↦ lk.not_ge ((mem k).mp h).2.le⟩
  have connected := Torso.trace a b H S (Set.range p) S Set.Subset.rfl tied
  obtain ⟨_,⟨⟨hu,⟨u,rfl⟩⟩,uc⟩,_,⟨⟨hv,⟨v,rfl⟩⟩,vc⟩,edge⟩ :=
    outgoing connected C hit.1 hit.2
  obtain ⟨ju,ul⟩ := (mem u).mp uc
  have vj : v ≠ j := fun eq ↦ hj (eq ▸ hv)
  have vl : v ≠ l := fun eq ↦ hl (eq ▸ hv)
  rw [mem] at vc
  obtain ⟨_,_,_,T,within,link,ends⟩ := (boundary _ _ _ _ _ _ _).mp edge
  have arc : Arc a b H A (Set.range p) (p u) (p v) T :=
    ⟨fun _ h ↦ ⟨sub (within h).1,(within h).2⟩,link,ends⟩
  have ts : T ⊆ S := fun _ h ↦ (within h).1
  rcases lt_or_gt_of_ne vj with left | right
  · exact ⟨v,u,T,.inl ⟨left,ju,ul⟩,hv,hu,ts,(extend _ _ _ _ _ _ _ _ arc).1⟩
  exact ⟨u,v,T,.inr ⟨ju,ul,by omega⟩,hu,hv,ts,arc⟩

theorem normalize : Normalize := by
  intro E V n a b H A p inj no
  unfold Uncrossed at no
  push Not at no
  obtain ⟨S,sub,T,sub',tied,tied',dis,i,j,k,l,ij,jk,kl,hi,hj,hk,hl⟩ := no
  obtain ⟨u,v,X,alt,hu,hv,xs,arc⟩ := shorten a b H A p inj S sub tied i j k l
    (.inl ⟨ij,jk,kl⟩) hi hk (fun h ↦ Set.disjoint_left.mp dis h hj)
    (fun h ↦ Set.disjoint_left.mp dis h hl)
  obtain ⟨r,s,Y,order,_,_,yt,arc'⟩ := shorten a b H A p inj T sub' tied' j u l v
    alt.symm hj hl (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hv)
  rcases order with ⟨ru,us,sv⟩ | ⟨ur,rv,vs⟩
  · exact ⟨r,u,s,v,Y,X,ru,us,sv,(dis.mono xs yt).symm,arc',arc⟩
  exact ⟨u,r,v,s,X,Y,ur,rv,vs,dis.mono xs yt,arc,arc'⟩

end GroupOptimization.GeneralDeltaIP.Rural
