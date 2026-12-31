import GeneralDeltaIP.RegionPacking.Local
import GeneralDeltaIP.RegionCover.Results
import GeneralDeltaIP.FlowPacking.Results
import GeneralDeltaIP.Centered.Results

/-! # From a family of local displays to the global packing and splitting statements -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Gain Matrix Finset
open scoped Classical

theorem positiveReduction : PositiveReduction := by
  intro showRegions k
  obtain ⟨b,bound⟩ := displayPacking k
  refine ⟨k * (3 * (2 * (k+1)) + b) + 1,by omega,?_⟩
  intro N h T F tu full lim ι _ f w circ nn cap
  obtain ⟨n,e,E,π,R,c,root,parts⟩ := showRegions T F tu full lim
  have lift (i) : ∃ y, realMatrix E *ᵥ y = 0 ∧ y ∘ π = realGain (f i) := by
    apply c.up
    rw [real_image,(circ i).1.2.2.1]
    ext
    simp [realGain]
  choose g ker proj using lift
  let S := fun i ↦ active π (g i)
  have eq (i) : S i = used (f i) := active_eq (proj i)
  have ne (i) : (S i).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (circ i).1.2.2.2
    rw [eq]
    exact ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
  have hlim : Limit (fun A ↦ ∃ i, S i = A) k := by
    apply limit_of_lifts lim
    rintro _ ⟨i,rfl⟩
    rw [eq]
    exact ⟨f i,(circ i).1,fun j hj ↦ by_contra fun hn ↦ hj (mem_filter.mpr ⟨mem_univ j,hn⟩)⟩
  obtain ⟨C,sub,size,hit⟩ := regionCover R S root ne hlim
  have load j := (tracePacking _ _ _ _ c tu full lim f g w circ ker proj nn cap j).le
  let P := fun B i ↦ Crosses (S i) B ∨ Central R B (S i)
  let cost := 3 * (2 * ((k : ℝ) + 1)) + b
  have each (B) (hb : B ∈ C) : (∑ i ∈ univ.filter (P B), w i) ≤ cost := by
    obtain ⟨⟨J,small,sep⟩,display⟩ := parts B (sub hb)
    exact region_bound (R := R) c circ ker proj nn load small sep (bound _ display)
  refine (mass_of_cover nn C P hit (B := cost) ?_).trans ?_
  · intro B hB
    convert each B hB using 3
  have le : (C.card : ℝ) * cost ≤ k * cost :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by unfold cost; positivity)
  refine le.trans ?_
  unfold cost
  push_cast
  linarith

theorem splitting_of_displays (regions : RegionDisplays) (marked : CenteredPacking) :
    GeneralSplitting ∧ GeneralLift :=
  packingInputs (positiveReduction regions) marked

end GroupOptimization.GeneralDeltaIP.Packing
