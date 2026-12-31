import GeneralDeltaChallenges.TrackNetDetour

/-! # Trimming a connection and isolating its component -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

theorem truncate : Truncate := by
  rintro V G D X Y dis ⟨x,hx,y,hy,_,_,path⟩
  by_contra bad
  let O := D \ (X ∪ Y)
  have step (v : V) (p : Relation.ReflTransGen (link G D) x v) :
      v ∈ X ∨ ∃ a ∈ X ∩ D, ∃ u, G a u ∧ connects G O u v := by
    induction p with
    | refl => exact .inl hx
    | @tail v w _ e ih =>
      by_cases hw : w ∈ X
      · exact .inl hw
      right
      rcases ih with hv | ⟨a,ha,u,enter,walk⟩
      · have notY : w ∉ Y :=
          fun h ↦ bad ⟨v,⟨hv,e.1⟩,w,⟨h,e.2.1⟩,.inl e.2.2⟩
        have wo : w ∈ O := ⟨e.2.1,fun hit ↦ hit.elim hw notY⟩
        exact ⟨v,⟨hv,e.1⟩,w,e.2.2,wo,wo,.refl⟩
      have notY : w ∉ Y :=
        fun h ↦ bad ⟨a,ha,w,⟨h,e.2.1⟩,.inr ⟨u,v,enter,e.2.2,walk⟩⟩
      have wo : w ∈ O := ⟨e.2.1,fun hit ↦ hit.elim hw notY⟩
      exact ⟨a,ha,u,enter,walk.1,wo,walk.2.2.tail ⟨walk.2.1,wo,e.2.2⟩⟩
  rcases step y path with hit | ⟨_,_,_,_,walk⟩
  · exact Set.disjoint_left.mp dis hit hy
  exact walk.2.1.2 (.inr hy)

theorem isolate : Isolate := by
  rintro V G D x y sym conn
  let F := {v | connects G D x v}
  have lift (v : V) (p : Relation.ReflTransGen (link G D) x v) :
      Relation.ReflTransGen (link G F) x v := by
    induction p with
    | refl => exact .refl
    | tail prev e ih =>
      exact ih.tail ⟨⟨conn.1,e.1,prev⟩,⟨conn.1,e.2.1,prev.tail e⟩,e.2.2⟩
  have back (v : V) (p : Relation.ReflTransGen (link G F) x v) :
      Relation.ReflTransGen (link G F) v x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.2.1,e.1,sym _ _ e.2.2⟩
  refine ⟨F,fun _ h ↦ h.2.1,⟨conn.1,conn.1,.refl⟩,conn,?_⟩
  intro u hu v hv
  exact ⟨hu,hv,(back u (lift u hu.2.2)).trans (lift v hv.2.2)⟩

end GroupOptimization.GeneralDeltaIP.TrackNet
