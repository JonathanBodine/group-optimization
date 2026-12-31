import GeneralDeltaChallenges.LiftGridGround
import GeneralDeltaIP.Torso.Results
import GeneralDeltaIP.CarveAttach.Results

/-! # Lifting the separation of a window to the original graph -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open WallGraph Rectangle

theorem stop_of : Anchors → Stop := by
  intro anchors E V F _ G o L Z p c d q P n x y u v R A sheet zone S sub tied off meet
  obtain ⟨left,right,mid,rim⟩ := anchors sheet zone
  obtain ⟨_,z,_,_,rfl,page⟩ := zone.page
  obtain ⟨_,_,retain,_⟩ := Carve.attach page.row page.col page.reg
  obtain ⟨T,base,hit⟩ : ∃ T, Anchor G o Z A (Set.range z) T ∧ (S ∩ T).Nonempty := by
    obtain ⟨w,hw,hl|hr⟩ := meet
    · exact ⟨L,left,w,hw,hl⟩
    exact ⟨_,right,w,hw,hr⟩
  apply Set.disjoint_left.mpr
  intro w hw hm
  let D := (S ∪ T) ∪ middle P x y u v
  have conn : Tied G.a G.b (Torso.ordinary G o) D :=
    (tied.merge base.tied hit).merge mid.tied ⟨w,Or.inl hw,hm⟩
  have low : D ⊆ {o}ᶜ := Set.union_subset (Set.union_subset sub base.low) mid.low
  have trace := Torso.trace G.a G.b _ _ Z D low conn
  have miss : Disjoint (D ∩ Z) (Set.range z) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨((hs|ht)|hm),hz⟩ hr
    · exact Set.disjoint_left.mp off hs (rim hr)
    · exact Set.disjoint_left.mp base.miss ⟨ht,hz⟩ (Or.inr hr)
    exact Set.disjoint_left.mp mid.miss ⟨hm,hz⟩ (Or.inr hr)
  obtain ⟨i,hi⟩ := mid.hit
  have inside : i ∈ A := by
    by_contra ha
    apply Set.disjoint_left.mp mid.miss hi
    by_cases hr : i ∈ Set.range z
    · exact Or.inr hr
    exact Or.inl (fun h ↦ hr (h.resolve_left ha))
  have all := retain _ trace miss ⟨i,⟨Or.inr hi.1,hi.2⟩,inside⟩
  obtain ⟨j,hj⟩ := base.hit
  exact Set.disjoint_left.mp base.miss hj (Or.inl (all ⟨Or.inl (Or.inr hj.1),hj.2⟩))

end GroupOptimization.GeneralDeltaIP.LiftGrid
