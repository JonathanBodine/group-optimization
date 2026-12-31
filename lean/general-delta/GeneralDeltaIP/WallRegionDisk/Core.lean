import GeneralDeltaChallenges.WallRegionDisk
import GeneralDeltaIP.WallRegionDrawn.Results
import GeneralDeltaIP.WallRegionFrame.Results
import GeneralDeltaIP.WallRegionDiameter.Core
import GeneralDeltaIP.WallRegionNear.Results
import GeneralDeltaIP.WallRegionAll.Results

/-! # Alignment on a disk and on the whole panel -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall
open scoped Classical

theorem disk_of_alignment (align : Alignment) : Disk := by
  intro a m t P L c u D large deep pol contains
  obtain ⟨W,high,inner,outer,nodes⟩ := frame a m t P c (8*u) (by omega)
    (deep.mono (by omega))
  have touches : P.touches W.tiles ⊆ D := by
    rintro e ⟨v,hv,atTile⟩
    exact contains ⟨v,hv,show far (80*u) c v by
      have near := outer _ atTile
      unfold far within close at near ⊢
      omega⟩
  have allNear (e) (he : e ∈ P.touches (ball c u)) : P.loc e ⊆ W.tiles := by
    obtain ⟨v,hv,near⟩ := he
    change far u c v at near
    intro w hw
    have dist := (located a m t P e).2.2 v hv w hw
    apply inner
    unfold far within close at near dist ⊢
    omega
  have sub : P.touches (ball c u) ⊆ D := by
    intro e he
    obtain ⟨v,hv⟩ := (located a m t P e).1
    exact touches ⟨v,hv,allNear e he hv⟩
  have rel : ∀ e ∈ P.touches (ball c u), W.related e := by
    intro e he
    rcases e.property with ⟨i,used,eq⟩|⟨d,_,eq⟩
    · refine .inr ⟨i,eq.symm,?_⟩
      obtain ⟨w,hw,near⟩ := he
      rw [physicalSites a m t P e i eq.symm] at hw
      obtain ⟨v,ne,rfl,hit⟩ := hw
      exact nearLink a m t P W c u large (deep.mono (by omega)) nodes _ used v ne hit near
    exact .inl ((drawn a m t P W).2.2.2.2 e ⟨d,eq.symm⟩ (allNear e he))
  obtain ⟨together,width⟩ := align a m t P W L D _ pol touches sub rel
  exact ⟨together,fun w pos fit ↦ width w pos (fit.trans high)⟩

theorem universal_of_alignment (align : Alignment) : Universal := by
  intro a m t P L large pol
  have rel (e : P.Labels) (_ : e ∈ Set.univ) : P.all.related e := by
    rcases e.property with ⟨i,used,eq⟩|⟨d,_,eq⟩
    · exact .inr ⟨i,eq.symm,allLink a m t P large _ used⟩
    exact .inl ((drawn a m t P P.all).2.2.2.2 e ⟨d,eq.symm⟩ (located a m t P e).2.1)
  exact (align a m t P P.all L _ _ pol (Set.subset_univ _) Set.Subset.rfl rel).1

end GroupOptimization.GeneralDeltaIP.WallRegion
