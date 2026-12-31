import GeneralDeltaChallenges.LiftGrid
import GeneralDeltaIP.CarveAttach.Results

/-! # Avoiding enlarged interiors and locating a contact with the apex -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

theorem safe_of : Touch → Safe := by
  intro touch E V F a b H U Z X S m k p c d q P x y u v R A win zu xa su tied hit off
  obtain ⟨_,z,_,_,rfl,page⟩ := win.page
  obtain ⟨fr,ends,_,_⟩ := Carve.attach page.row page.col page.reg
  apply Set.disjoint_left.mpr
  intro w hw hb
  rcases touch a b H U Z X S zu (xa.trans win.sub) su tied hit ⟨w,hw,hb⟩ with
    ⟨s,hs,hx⟩ | ⟨s,hs,t,ht,e,he,edge⟩
  · exact Set.disjoint_left.mp off hs (Or.inl (xa hx))
  apply Set.disjoint_left.mp off hs
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (ends (fr ⟨he,Or.inr (xa ht)⟩)).2.1
  exact (ends (fr ⟨he,Or.inl (xa ht)⟩)).2.2

theorem dirty : Dirty := by
  intro E V G o Z X B H notClean sub off rim
  by_contra miss
  have clean : Disjoint B (Torso.mark G H) := by
    apply Set.disjoint_left.mpr
    rintro w hw (hr | ⟨e,⟨he,ne⟩,rfl⟩ | ⟨e,⟨he,ne⟩,rfl⟩)
    · exact Set.disjoint_left.mp rim hw hr
    · have eq : G.b e = o := by
        by_contra no
        exact ne ⟨he,off hw,no⟩
      exact miss ⟨_,hw,e,he,Or.inr ⟨rfl,eq⟩⟩
    have eq : G.a e = o := by
      by_contra no
      exact ne ⟨he,no,off hw⟩
    exact miss ⟨_,hw,e,he,Or.inl ⟨eq,rfl⟩⟩
  apply notClean
  refine ⟨clean.mono_left (fun _ hx ↦ sub (Or.inl hx)),fun T ↦ clean.mono_left ?_⟩
  exact fun _ ht ↦ sub (Or.inr ⟨T.val,T.property.1,T.property.2,ht⟩)

end GroupOptimization.GeneralDeltaIP.LiftGrid
