import GeneralDeltaChallenges.WallRegionBands
import GeneralDeltaIP.WallRegionCentral.Results
import GeneralDeltaIP.WallRegionReflect.Results
import GeneralDeltaIP.WallRegionLocated.Results

/-! # A marked band separates the central disk from peripheral labels -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall
open scoped Classical

theorem barrier_of_remote (sep : Remote) : Barrier := by
  intro a m t P M _ L z s f c u X Y model mid large room disk encloses belt
  let B := P.blocks z (ball c (2*u))
  let I := B \ Y
  let O := (B ∪ Y)ᶜ
  obtain ⟨free,closeB⟩ := central a m t P L z s f model c mid (2*u) (by omega)
    (ball c (2*u)) Set.Subset.rfl
  have freeY : Y ⊆ Brick.free z P.B := encloses.2.trans
    (central a m t P L z s f model c mid (128*u) (by omega)
      (ring c u (128*u)) (fun _ h ↦ h.1)).1
  -- A block outside the band cannot meet the annulus that the band encloses.
  have near : ∀ v ∈ P.sites (z ⁻¹' I), far (2*u) c v := by
    intro v hv
    rw [sites] at hv
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
    have bound : far (2*u + reach a m) c v := closeB
      (loc_le_sites (P := P) (S := z ⁻¹' B) (e := e) he.1 loc)
    by_contra miss
    apply he.2
    apply encloses.1
    refine ⟨e,⟨v,loc,?_,miss⟩,rfl⟩
    unfold far within close at bound ⊢
    omega
  have away : ∀ v ∈ P.sites (z ⁻¹' O), ¬ far (8*(2*u)) c v := by
    intro v hv inside
    rw [sites] at hv
    obtain ⟨e,he,loc⟩ := Set.mem_iUnion₂.mp hv
    apply he
    by_cases hit : far (2*u) c v
    · exact .inl ⟨e,⟨v,loc,hit⟩,rfl⟩
    right
    apply encloses.1
    refine ⟨e,⟨v,loc,?_,hit⟩,rfl⟩
    unfold far within close at inside ⊢
    omega
  have split := (sep a m t P L z s f c (2*u) I O model mid
    (by omega) (by omega) near away).2
  refine ⟨s ⁻¹' I,s ⁻¹' O,?_,?_,?_,?_,split⟩
  · exact Set.disjoint_left.mpr fun _ hi ho ↦ ho (.inl hi.1)
  · ext j
    simp only [I,O,Set.mem_preimage,Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff]
    tauto
  · intro j hj
    obtain ⟨e,eq⟩ := (reflect L z s f model.clean model.shows).uses (Set.mem_range_self j)
    obtain ⟨v,loc⟩ := (located a m t P e).1
    have here : far (u/2) c v := disk (loc_le_sites
      (show e ∈ z ⁻¹' X from (show z e ∈ X by rw [eq]; exact hj)) loc)
    refine ⟨⟨e,⟨v,loc,?_⟩,eq⟩,?_⟩
    · change far (2*u) c v
      unfold far within close at here ⊢
      omega
    intro hy
    exact (belt (loc_le_sites
      (show e ∈ z ⁻¹' Y from (show z e ∈ Y by rw [eq]; exact hy)) loc)).2 here
  intro j peripheral hit
  exact peripheral (show s j ∈ Brick.free z P.B from hit.elim (fun h ↦ free h) (fun h ↦ freeY h))

end GroupOptimization.GeneralDeltaIP.WallRegion
