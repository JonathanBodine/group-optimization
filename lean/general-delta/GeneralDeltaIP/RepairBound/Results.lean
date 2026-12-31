import GeneralDeltaChallenges.RepairCount
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairPins.Results

/-! # Bounding the mark rank by the number of exceptional releases -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Binary Module
open scoped Classical

theorem fewExceptional_of_compare (cnt : CountPatterns) (cmp : CompareReleases) :
    FewExceptional := by
  intro I _ U O K u H D few detect W Y B valid charts
  have get (d) (hd : d ∈ excSet W D O B) :
      ∃ x, release W D d x ∧ Exceptional Y O B x := hd.2
  choose! x rel exc using get
  apply cnt (⋃ i, B i) (excSet W D O B) x
  intro d hd f hf same
  have onK := cmp U O K u H D few B valid charts d hd.1 (x d) (rel d hd) (exc d hd)
    f hf.1 (x f) (rel f hf) (exc f hf) same
  have eq := (detect.restrict (cut_le U H)).agree (rel d hd).1 (rel f hf).1 onK
  by_contra ne
  have atD := congrFun eq d
  rw [(rel d hd).2 d hd.1, (rel f hf).2 d hd.1, ite_eq_left rfl, ite_eq_right ne] at atD
  exact one_ne_zero atD

theorem markRankBound_of_count (exc : FewExceptional) (clr : ClearPins) : MarkRankBound := by
  intro I _ U O K u H D few detect
  let W := center U H
  let Y := center W D
  have dim : finrank (ZMod 2) Y = u := few.valid.2.2.2
  obtain ⟨B, valid, charts, small⟩ := threeCharts_of_basis chartOn Y O few.valid.2.2.1
  rw [dim] at small
  let A := ⋃ i, B i
  let P := A ∪ excSet W D O B
  let V := center W P
  have count : P.ncard ≤ 3*u + 2^(3*u) :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add small
      ((exc U O K u H D few detect B valid charts).trans (Nat.pow_le_pow_right (by decide) small)))
  have sub : project V (O \ A) ≤ project Y (O \ A) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_project.mp hz
    obtain ⟨mem, zero⟩ := mem_cut.mp hx
    obtain ⟨y, hy, agree⟩ := clr W D O B (freePins U O K u H D few) x mem
      (fun i hi ↦ zero i (.inr hi))
    exact mem_project.mpr ⟨y, hy, funext fun i ↦ (agree i.val i.property).symm⟩
  have ker : center V (O \ A) ≤ center W O := by
    intro x hx
    obtain ⟨hv, zero⟩ := mem_cut.mp hx
    obtain ⟨mem, pin⟩ := mem_cut.mp hv
    refine mem_cut.mpr ⟨mem, fun i hi ↦ ?_⟩
    by_cases hit : i ∈ A
    · exact pin i (.inl hit)
    exact zero i ⟨hi, hit⟩
  have images := Submodule.finrank_mono sub
  have kernels := Submodule.finrank_mono ker
  have yRank := (rankRules Y (O \ A)).2.2
  have cost : finrank (ZMod 2) W ≤ finrank (ZMod 2) V + P.ncard := sectionRank W P
  rw [← (rankRules W O).2.2, ← (rankRules V (O \ A)).2.2] at cost
  rw [dim] at yRank
  unfold markRank
  change finrank (ZMod 2) (project W O) ≤ _
  omega

end GroupOptimization.GeneralDeltaIP.PairRepair
