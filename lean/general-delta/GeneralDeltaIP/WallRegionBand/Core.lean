import GeneralDeltaChallenges.WallRegionBand
import GeneralDeltaIP.WallRegionHub.Results
import GeneralDeltaIP.WallRegionDisk.Results

/-! # Joining disks across a band using the labels at adjacent sites -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall Relations
open scoped Classical

theorem overlap : Overlap := by
  intro a m t P L D X inside tie localTie
  have center (v) (e) (he : v ∈ P.loc e) : e ∈ P.touches (ball v 1) :=
    ⟨v,he,by simp [ball,far,within,close]⟩
  constructor
  · rintro e ⟨v,he,hv⟩
    exact (localTie v hv).1 (center v e he)
  intro S mask
  let w : Bits (Site P.r) := fun v ↦ if P.touches (ball v 1) ⊆ S then 1 else 0
  have side (v) (hv : v ∈ X) (e) (he : e ∈ P.touches (ball v 1)) :
      w v = if e ∈ S then 1 else 0 := by
    rcases (localTie v hv).2 S mask with sub|sub
    · simp [w,sub,sub he]
    have outside : e ∉ S := sub he
    have no : ¬ P.touches (ball v 1) ⊆ S := fun h ↦ outside (h he)
    simp [w,no,outside]
  have edge (i : Link P.r) (loX : lo P.r i ∈ X) (hiX : hi P.r i ∈ X) :
      w (lo P.r i) = w (hi P.r i) := by
    obtain ⟨e,he⟩ := occupied a m t P _ (inside loX)
    have near : lo P.r i ∈ ball (hi P.r i) 1 := by
      have adj := (wallSteps P.r _ _).mp ⟨i,rfl,rfl⟩
      simp only [ball,Set.mem_ofPred_eq,far,within,close]
      omega
    exact (side _ loX e (center _ e he)).trans (side _ hiX e ⟨_,he,near⟩).symm
  obtain ⟨b,same⟩ := tie w edge
  by_cases h : b = 1
  · left
    rintro e ⟨v,he,hv⟩
    have eq := (same v hv).symm.trans (side v hv e (center v e he))
    by_contra miss
    simp [h,miss] at eq
  right
  rintro e ⟨v,he,hv⟩ mem
  exact h ((same v hv).symm.trans ((side v hv e (center v e he)).trans (ite_eq_left mem)))

theorem band_of_longBelt (long : LongBelt) : Band := by
  intro a m t P L c u D size deep pol sub
  have pos : 10 ≤ start a m := by unfold start; omega
  refine overlap a m t P L D _ ?_ (long _ u c (by omega) deep.1) ?_
  · intro v hv
    have near := hv.1
    apply deep.2
    unfold far within close at near ⊢
    omega
  intro v hv
  simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv
  have room : P.deep v (80 * start a m) := by
    constructor
    · have bounds := deep.1
      unfold depth at bounds ⊢
      omega
    intro z hz
    apply deep.2
    unfold far within close at hz ⊢
    omega
  have incl : P.touches (ball v (80 * start a m)) ⊆ D := by
    rintro e ⟨z,he,hz⟩
    apply sub
    refine ⟨z,he,?_⟩
    simp only [ball,ring,Set.mem_ofPred_eq,far,within,close] at hz ⊢
    omega
  have together := (disk a m t P L v (start a m) D le_rfl room pol incl).1
  have small : P.touches (ball v 1) ⊆ P.touches (ball v (start a m)) := by
    rintro e ⟨z,he,hz⟩
    refine ⟨z,he,?_⟩
    simp only [ball,Set.mem_ofPred_eq,far,within,close] at hz ⊢
    omega
  exact ⟨small.trans together.1,fun S mask ↦ (together.2 S mask).imp small.trans small.trans⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
