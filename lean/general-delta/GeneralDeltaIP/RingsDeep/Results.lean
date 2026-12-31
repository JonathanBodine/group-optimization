import GeneralDeltaChallenges.RingsDeep
import GeneralDeltaIP.RingsTwin.Results
import GeneralDeltaIP.RingsApproach.Results
import GeneralDeltaIP.SurfaceLanding.Results
import GeneralDeltaIP.TerraceInduced.Results

/-! # Choosing a well-separated pair of rings and ordering the barrier -/

namespace GroupOptimization.GeneralDeltaIP.Rings

theorem select : Select := by
  intro E V _ _ d m n l w t a b H f u p deep pos high small
  obtain ⟨i,j,D,K,P,lo,gap,hi,cut,pack,eq,size⟩ :=
    twin a b H (Set.range u) (ring f) n w (pad w t)
      (fun r le hr ↦ small r le (hr.trans high))
  have low : ∀ x ∈ Set.range u, f x < 2*i := by
    rintro _ ⟨k,rfl⟩
    rw [deep.rim]
    omega
  obtain ⟨A,barrier⟩ := approach a b H f (Set.range u) D K P i j deep.graded low
    (by omega) cut pack eq
  exact ⟨i,j,A,K,lo,gap,hi.trans high,size,barrier⟩

theorem landing : Landing := by
  rintro E V _ _ d m n l a b H f u p deep D K i j h
    ⟨cut,low,bound,⟨g,dis,paths⟩,_⟩ lt size
  refine Surface.arrive (L := g) deep.inj cut.side cut.apart size ⟨dis,?_⟩
  intro k
  obtain ⟨tied,start,meet,sub⟩ := paths k
  refine ⟨(Terrace.restricted _ _ _ _).mpr ?_,start,meet,sub⟩
  have below : g k ⊆ {x | f x < 2*j} := by
    intro x hx
    change f x < 2*j
    rcases sub hx with rfl | hd
    · have := bound _ k.property
      omega
    have := low _ hd
    omega
  have inner := Terrace.lift a b H _ _ below ((Terrace.restricted a b H _).mp tied)
  exact inner.more (fun _ he ↦ ⟨he.1,Or.inl he.2.1⟩)

end GroupOptimization.GeneralDeltaIP.Rings
