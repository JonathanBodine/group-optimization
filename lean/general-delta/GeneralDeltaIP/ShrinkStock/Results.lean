import GeneralDeltaChallenges.ShrinkStock
import GeneralDeltaIP.ShrinkTile.Results
import GeneralDeltaIP.RemovalSum.Results
import Mathlib.Data.Fintype.Prod

/-! # Mark all slots and charge the shared intersection once -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

theorem shrinkStock : ShrinkStock := by
  intro V K G _ _ _ m d L F M b f g B t r bound hb hf stock
  have deg : Degree (Fintype.card (Fin d)) f := by simpa using hf
  choose mark keep using fun i ↦
    shrinkTile r bound stock.mem hb deg (stock.good i) (stock.offers i)
  let P := univ.image fun a : Fin m × Fin d ↦ mark a.1 a.2
  refine ⟨P, card_image_le.trans (by simp), ?_⟩
  intro S hs disj
  have miss (i : Fin m) (j : Fin d) : mark i j ∉ S := fun h ↦
    disjoint_left.mp disj h (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩)
  choose u good sub offers using fun i ↦ keep i S hs (miss i)
  have cuts (i : Fin m) : B \ (t i).whole ∈ L ∧ M - F (B \ (t i).whole) ≤ b := by
    obtain ⟨mem, val⟩ := stock.offers i univ
    exact ⟨mem, by unfold Tile.whole; linarith only [val]⟩
  obtain ⟨legal, total⟩ := removalSum univ (fun i ↦ (t i).whole) r bound stock.mem hs
    (fun i _ ↦ (stock.good i).sub) (fun i _ j _ ↦ stock.split i j) (fun i _ ↦ cuts i)
  refine ⟨u, fun i ↦ M - F (B \ ((t i).whole \ S)), ?_, ?_, ?_, good, ?_, ?_⟩
  · exact fun i ↦ sub_nonneg.mpr (bound _ (legal i (mem_univ i)))
  · simpa using total
  · exact fun i j h ↦ (stock.split i j h).mono
      ((sub i).trans sdiff_subset) ((sub j).trans sdiff_subset)
  · exact fun i ↦ disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (sub i hx)).2
  · intro i
    simpa [tax] using offers i

end GroupOptimization.GeneralDeltaIP.PolyHit
