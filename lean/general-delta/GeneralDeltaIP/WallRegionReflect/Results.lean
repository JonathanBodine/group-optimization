import GeneralDeltaChallenges.WallRegionReflect
import GeneralDeltaIP.WallRegionCells.Results
import GeneralDeltaIP.WallRegionTransfer.Results
import GeneralDeltaIP.QuotientRank.Results

/-! # Reflection of connectedness and independent projections on the marks -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations QuotientDevice
open scoped Classical

theorem reflect : Reflect := by
  intro E M C _ _ _ U t s f clean shows
  have marks := cells U t s f clean shows
  obtain ⟨pr,du⟩ := both U t s f shows
  refine ⟨marks.1,?_,?_,fun X Y dis ↦ (sameApart _ _ _ _ pr X Y dis).mp,
    fun X Y dis ↦ (sameApart _ _ _ _ du X Y dis).mp⟩
  · rintro _ ⟨j,rfl⟩
    by_contra out
    have empty : t ⁻¹' {s j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi ↦ out ⟨i,hi⟩
    have fr := frameOn U t s f clean shows
    obtain ⟨y,hy,nz⟩ := fr.live j
    have eq := fr.blockMap {s j} y hy
    rw [empty,Set.indicator_empty] at eq
    change f 0 = _ at eq
    rw [map_zero] at eq
    have here : j ∈ s ⁻¹' {s j} := rfl
    exact nz ((Set.indicator_of_mem here (f y)).symm.trans (congrFun eq.symm j))
  intro X conn
  refine ⟨Set.Subset.rfl,?_⟩
  intro S mask
  obtain ⟨Y,assign⟩ := follows _ _ marks X S mask
  have lifted : Mask (U.map f) (s ⁻¹' X) (s ⁻¹' Y) := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := mask x hx
    refine ⟨y,hy,?_⟩
    intro i hi
    rw [eq i hi]
    simp only [Set.indicator,Set.mem_preimage,assign i hi]
  rcases conn.2 Y ((sameMask _ _ _ _ pr X Y).mpr lifted) with sub | sub
  · exact .inl fun i hi ↦ (assign i hi).mpr (sub hi)
  exact .inr fun i hi hit ↦ sub hi ((assign i hi).mp hit)

end GroupOptimization.GeneralDeltaIP.WallRegion
