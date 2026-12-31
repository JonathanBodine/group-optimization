import GeneralDeltaChallenges.DifferenceBlocks
import GeneralDeltaIP.MixedDifference.Results

/-! # Restricting blocks to a new part of the ground set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V I J K G : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
  [AddCommGroup K] [AddCommGroup G]
variable {L : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {f : Finset V → K} {g : Finset V → G} {B S : Finset V} {t : Tile V I}

omit [DecidableEq I] in
theorem Tile.cut_sub (t : Tile V I) (A : Finset I) : t.cut A ⊆ t.whole := by
  exact union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ (subset_univ _))

omit [DecidableEq I] [Fintype I] in
@[simp] theorem Tile.cut_empty (t : Tile V I) : t.cut ∅ = t.common := by simp [cut]

omit [DecidableEq I] [Fintype I] in
@[simp] theorem Tile.cut_singleton (t : Tile V I) (i : I) :
    t.cut {i} = t.common ∪ t.slots i := by simp [cut]

omit [DecidableEq I] in
theorem Tile.Good.common_sub (h : t.Good B f) : t.common ⊆ B :=
  subset_union_left.trans h.sub

omit [DecidableEq I] in
theorem Tile.Good.slot_sub (h : t.Good B f) (i : I) : t.slots i ⊆ B :=
  (subset_biUnion_of_mem t.slots (mem_univ i)).trans (subset_union_right.trans h.sub)

omit [DecidableEq I] [Fintype I] in
theorem union_restrict (D : I → Finset V) (A : Finset I) (B : Finset V) :
    (A.biUnion fun i => D i \ B) = A.biUnion D \ B := by
  ext x
  simp only [mem_biUnion, mem_sdiff]
  grind

omit [DecidableEq I] [Fintype I] in
theorem Tile.trim_cut (t : Tile V I) (B : Finset V) (A : Finset I) :
    (t.trim B).cut A = t.cut A \ B := by
  simp only [cut, trim, union_restrict, union_sdiff_distrib]

omit [DecidableEq I] in
theorem Tile.trim_whole (t : Tile V I) (B : Finset V) :
    (t.trim B).whole = t.whole \ B := t.trim_cut B univ

theorem tileTransfer : TileTransfer := by
  intro V I K _ _ _ _ B S f t hf ht
  have ha : Apart univ (t.trim B).slots :=
    ht.apart.mono (fun _ => sdiff_subset)
  have hsub (i : I) : (t.trim B).slots i ⊆ B ∪ univ.biUnion t.slots :=
    sdiff_subset.trans ((subset_biUnion_of_mem t.slots (mem_univ i)).trans subset_union_right)
  refine ⟨by rw [Tile.trim_whole]; exact sdiff_subset.trans (ht.sub.trans subset_union_right),
    ha, fun i => (ht.free i).mono sdiff_subset sdiff_subset, ?_⟩
  have h : top (fun X => f (B ∪ X)) t.slots = top f (t.trim B).slots := by
    rw [← anchorFree hf ha hsub, top]
    apply alternating_congr
    intro A _
    exact congrArg f (by
      simp only [Tile.trim, union_restrict]
      ext x
      simp only [mem_union, mem_sdiff, mem_biUnion]
      grind)
  rw [← h]
  exact ht.active

end GroupOptimization.GeneralDeltaIP.PolyHit
