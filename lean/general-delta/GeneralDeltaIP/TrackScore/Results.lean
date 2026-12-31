import GeneralDeltaChallenges.TrackScore
import GeneralDeltaIP.BorderDiagonal.Results

/-! # Thresholds witnessed by the columns in each input class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

theorem heightOrder : HeightOrder := by
  intro R C S T _ A d i j good same
  change (supportAt A d i).ncard ≤ (supportAt A d j).ncard ↔ _
  refine ⟨fun le ↦ ?_,Set.ncard_le_ncard⟩
  rcases ferrers A d i j good same with inc|dec
  · exact inc
  exact (Set.eq_of_subset_of_ncard_le dec le).symm.subset

theorem scoreAxis : ScoreAxis := by
  intro I R C S T _ A d p good group i j lt
  have bad : ¬supportAt A d (p j) ⊆ supportAt A d (p i) :=
    mt (heightOrder A d _ _ good (group j i)).mpr (not_le.mpr lt)
  obtain ⟨c,⟨feed,hit⟩,miss⟩ := Set.not_subset.mp bad
  refine ⟨c,feed,?_,?_⟩
  · intro r low
    have sub := (heightOrder A d _ _ good (group r i)).mp low
    have ne : A.entry (p r) c ≠ 1 := fun h ↦ miss (sub ⟨feed,h⟩)
    exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ ne
  intro r high
  have sub := (heightOrder A d _ _ good (group j r)).mp high
  have h : A.entry (p r) c = 1 := (show c ∈ supportAt A d (p r) from sub ⟨feed,hit⟩).2
  rw [h]
  exact one_ne_zero

theorem line : Line := by
  intro R C S T _ A D f good one group order j
  have pass (i) (hi : i ∈ D) (l) (hl : l ∈ D)
      (le : ((score A (A.feed j) i).val : ℤ) ≤ (score A (A.feed j) l).val)
      (hit : A.entry i j = 1) : A.entry l j = 1 := by
    have h : score A (A.feed j) i ≤ score A (A.feed j) l := Int.ofNat_le.mp le
    have sub := (heightOrder A (A.feed j) i l good (group i hi l hl)).mp h
    exact (show j ∈ supportAt A (A.feed j) l from sub ⟨rfl,hit⟩).2
  rcases order (A.feed j) with inc|dec
  · refine ⟨0,?_⟩
    intro i hi l hl le nz
    rcases le.eq_or_lt with eq|lt
    · exact one eq ▸ nz
    have hit := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ nz
    rw [pass i hi l hl (inc i hi l hl lt) hit]
    exact one_ne_zero
  refine ⟨1,?_⟩
  intro i hi l hl le nz hit
  rcases le.eq_or_lt with eq|lt
  · exact nz ((congrArg (fun a ↦ A.entry a j) (one eq)).trans hit)
  exact nz (pass l hl i hi (dec i hi l hl lt) hit)

end GroupOptimization.GeneralDeltaIP.Track
