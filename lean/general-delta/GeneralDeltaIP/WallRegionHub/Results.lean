import GeneralDeltaChallenges.WallRegionHub
import GeneralDeltaIP.WallRegionAll.Results
import GeneralDeltaIP.WallRegionDrawn.Results
import GeneralDeltaIP.WallRegionNet.Results

/-! # Clearance and occupied sites around the middle of a panel -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall Subdivision PortCut

theorem hub : Hub := by
  intro a m t P
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  exact (wallPoints P.r).2.1 (P.x + 12*t) (P.y + 6*t) (by unfold Point; split_ifs <;> omega)

theorem clearance : Clearance := by
  rintro a m t P c ⟨cx,cy⟩
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  constructor
  · intro v near
    unfold far within close at near
    refine ⟨by unfold depth; omega,?_⟩
    intro w hw
    unfold far within close at hw
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq]
    omega
  intro v hv near
  rw [sites] at hv
  obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨_,⟨i,out,rfl⟩,eq⟩ := he
  rw [linkLoc eq.symm] at loc
  simp only [step,P.shift.left,P.shift.right,Set.mem_insert_iff,Set.mem_singleton_iff] at loc
  have adj := (wallSteps _ _ _).mp ⟨i.1,rfl,rfl⟩
  apply out
  change lo _ i.1 ∈ square (12*t) (10*t) (4*t) (4*t)
  simp only [square,Set.mem_ofPred_eq]
  rcases loc with rfl|rfl <;>
    simp only [far,within,close,P.shift.column,P.shift.level] at near <;> omega

theorem occupied : Occupied := by
  intro a m t P v hv
  have size := P.high
  obtain ⟨width,height⟩ := panelSize P
  have point : Point P.r (col v+1) (row v) := by
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at hv
    unfold Point
    split_ifs <;> omega
  obtain ⟨w,wx,wy⟩ := (wallPoints P.r).2.1 _ _ point
  obtain ⟨i,left,_⟩ := (wallSteps P.r v w).mpr (.inl ⟨wx.symm,wy.symm⟩)
  let e : Steps P.D := ⟨i,0⟩
  have retained : e ∈ Set.range (step P.D P.l) := by
    by_contra miss
    have absent := (omitted P.r P.x P.y t P.D P.p P.l (by omega) P.shift e miss).1
    exact absent (show lo P.r i ∈ P.interior from left.symm ▸ hv)
  have mem : Sum.inr e ∈ P.labels := .inr ⟨e,retained,rfl⟩
  refine ⟨⟨_,mem⟩,?_⟩
  rw [linkLoc (i := e) rfl]
  exact .inl left.symm

end GroupOptimization.GeneralDeltaIP.WallRegion
