import GeneralDeltaChallenges.SceneryCuts
import GeneralDeltaIP.SceneryFrontier.Results
import GeneralDeltaIP.Scenery.Results

/-! # Converting frontiers into fan and annular cut tests -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open scoped Classical

theorem fanCutOf (before : Before) : FanCut := by
  rintro E V M _ _ G S p A B P c win col ⟨N,inst,D,q,R,front,fan⟩
  let u : outside A B P R → E := Subtype.val
  refine ⟨↥(outside A B P R),↥R,N,V,inferInstance,inferInstance,inst,inferInstance,
    exposed (reroute G c) S q u,c ∘ G.a ∘ Subtype.val,c ∘ G.b ∘ Subtype.val,
    Sum.elim q p,labels A B P R,keep A B P R,factor G S p A B P c D q R win col front,?_⟩
  rcases fan with small | ⟨I,fi,i,near,link⟩
  · exact Or.inl small
  obtain ⟨shift,free⟩ := viewInputs (reroute G c) (G.graph \ S) u q
  exact Or.inr ⟨I,V,fi,c ∘ G.a ∘ i,c ∘ G.b ∘ i,q,shift,free front.far.roots,
    before G S p A B P c D q u i win col front.far near,link⟩

theorem ringCutOf (before : Before) : RingCut := by
  intro E V _ _ n m G S p A B P c win col ring
  rcases ring with fan | ⟨d,D,q,R,front,ann,I,fi,i,near,link⟩
  · exact Or.inl (fanCutOf before G S p A B P c win col fan)
  let u : outside A B P R → E := Subtype.val
  obtain ⟨shift,free⟩ := viewInputs (reroute G c) (G.graph \ S) u q
  exact Or.inr ⟨↥(outside A B P R),↥R,V,inferInstance,inferInstance,inferInstance,d,
    exposed (reroute G c) S q u,c ∘ G.a ∘ Subtype.val,c ∘ G.b ∘ Subtype.val,
    Sum.elim q p,labels A B P R,keep A B P R,factor G S p A B P c D q R win col front,
    ann,shift,free front.far.roots,I,V,fi,c ∘ G.a ∘ i,c ∘ G.b ∘ i,q,
    before G S p A B P c D q u i win col front.far near,link⟩

end GroupOptimization.GeneralDeltaIP.Scenery
