import GeneralDeltaChallenges.JourneyPosts
import GeneralDeltaIP.WallGraphSector.Results

/-! # Assembling the radial posts and ring segments into a cylinder model -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open WallGraph

theorem assemble : Assemble := by
  intro E V h d a b p Y Q R A C posts dis links
  let B : Cylinder.Site d h → Set V := fun v ↦ A v.1 v.2 ∪ C v.1 v.2
  have unique {j k i l x} (ha : x ∈ A j i) (hb : x ∈ B (k,l)) : (j,i) = (k,l) := by
    have used := posts.subset j i ha
    have same : i = l := by
      by_contra ne
      rcases hb with h | h
      · exact Set.disjoint_left.mp (Q.dis ne) used (posts.subset k l h)
      exact Set.disjoint_left.mp ((links k).avoid l i (Ne.symm ne)) h used
    subst l
    have other : x ∈ A k i := hb.elim id fun hc ↦
      posts.visits k i ⟨(links k).onRing i hc,used⟩
    have eq : j = k := by_contra fun ne ↦ Set.disjoint_left.mp (posts.apart i ne) ha other
    rw [eq]
  refine ⟨B,⟨?_,?_,?_,?_⟩,fun i ↦ .inl (posts.start i)⟩
  · rintro ⟨j,i⟩
    exact (posts.live j i).mono Set.subset_union_left
  · rintro ⟨j,i⟩ ⟨k,l⟩ x (ha|hc) (hb|hd)
    · exact unique ha (.inl hb)
    · exact unique ha (.inr hd)
    · exact (unique hb (.inr hc)).symm
    have eq : j = k := by_contra fun ne ↦ Set.disjoint_left.mp (dis ne)
      ((links j).onRing i hc) ((links k).onRing l hd)
    subst k
    have same : i = l := by_contra fun ne ↦ Set.disjoint_left.mp ((links j).dis ne) hc hd
    rw [same]
  · rintro ⟨j,i⟩
    obtain ⟨x,used,hc⟩ := (links j).first i
    exact Tied.merge (posts.tied j i) ((links j).tied i)
      ⟨x,posts.visits j i ⟨(links j).onRing i hc,used⟩,hc⟩
  · rintro (⟨j,i⟩|⟨j,i⟩)
    · obtain ⟨x,hx,y,hy,edge⟩ := (links j).last i
      exact ⟨x,.inr hx,y,.inl (posts.visits j _ hy),edge⟩
    obtain ⟨x,hx,y,hy,edge⟩ := posts.step j i
    exact ⟨x,.inl hx,y,.inl hy,edge⟩

end GroupOptimization.GeneralDeltaIP.Journey
