import GeneralDeltaChallenges.LiftGridGround
import GeneralDeltaIP.RectangleWindow.Results
import GeneralDeltaIP.Torso.Results

/-! # The old rim and the two sides of a window give anchors -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Rooms Rectangle

variable {V : Type} (P : ℕ → ℕ → Set V) (Z : Set V) (n x y u v : ℕ)

private theorem rect_view :
    rect (view P Z) x y u v = rect P x y u v ∩ Z := by
  ext w
  constructor
  · rintro ⟨i,j,l,r,t,b,h,hz⟩
    exact ⟨⟨i,j,l,r,t,b,h⟩,hz⟩
  rintro ⟨⟨i,j,l,r,t,b,h⟩,hz⟩
  exact ⟨i,j,l,r,t,b,h,hz⟩

private theorem outer_view :
    outer (view P Z) n x y u v = outer P n x y u v ∩ Z := by
  ext
  simp only [outer,area,rect_view,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

private theorem border_view :
    border (view P Z) x y u v = border P x y u v ∩ Z := by
  ext
  simp only [border,middle,rect_view,Set.mem_sdiff,Set.mem_inter_iff]
  tauto

theorem anchors : Anchors := by
  intro E V F _ G o L Z p c d q P n x y u v R A sheet zone
  have fit := zone.fits
  have sub : R ⊆ border P x y u v := by
    have h := zone.body
    rw [border_view] at h
    exact h.trans Set.inter_subset_left
  have old := sheet.pair.old
  have new := sheet.pair.new
  have bounds := fit
  unfold Fits at bounds
  obtain ⟨_,z,e,t,eq,pg⟩ := zone.page
  have pin : p 0 ∈ L ∩ Z :=
    ⟨sheet.rim.corners (Set.mem_range_self _),sheet.core.corners (Set.mem_range_self _)⟩
  refine ⟨⟨sheet.rim.low,sheet.rim.tied,⟨p 0,pin⟩,?_⟩,
    ⟨fun _ h ↦ sheet.pair.inside h.1,outside old fit,?_,?_⟩,
    ⟨?_,(rectangular old (x+1) (y+1) (u-1) (v-1) (by omega) (by omega)
      (by omega) (by omega)).2,?_,?_⟩,sub⟩
  · have miss : Disjoint (L ∩ Z) R :=
      sheet.rim.off.mono Set.inter_subset_left
        (sub.trans (Set.sdiff_subset.trans (fit.sub P)))
    have tied := Torso.trace G.a G.b (Torso.ordinary G o) {o}ᶜ Z L sheet.rim.low sheet.rim.tied
    rw [Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr ?_,miss⟩
    intro w hw ha
    rw [← eq] at miss
    have all := (Carve.attach pg.row pg.col pg.reg).2.2.1 (L ∩ Z) tied miss ⟨w,hw,ha⟩
    exact Set.disjoint_left.mp pg.base (Set.mem_range_self _) (all pin)
  · obtain ⟨w,hw,hz⟩ := new.live 0 0 (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨w,⟨⟨0,0,by omega,by omega,by omega,by omega,hw⟩,?_⟩,hz⟩
    rintro ⟨i,j,_,_,_,_,h⟩
    have := old.apart 0 0 i j (by omega) (by omega) (by omega) (by omega) w hw h
    omega
  · rw [← outer_view]
    exact zone.aside
  · rintro w ⟨i,j,_,_,_,_,h⟩
    exact sheet.pair.inside ⟨i,j,by omega,by omega,by omega,by omega,h⟩
  · obtain ⟨w,hw,hz⟩ := new.live (x+1) (y+1) (by omega) (by omega)
    exact ⟨w,⟨x+1,y+1,le_rfl,by omega,le_rfl,by omega,hw⟩,hz⟩
  apply Set.disjoint_left.mpr
  intro w hw
  have inA : w ∈ A := by
    apply zone.inner
    unfold middle at *
    rwa [rect_view]
  exact fun h ↦ h.elim (fun off ↦ off (Or.inl inA)) (fun hit ↦ (sub hit).2 hw.1)

end GroupOptimization.GeneralDeltaIP.LiftGrid
