import GeneralDeltaIP.MixedOrder.Pairs
import GeneralDeltaIP.Lanes.Basic

/-! # Selecting mixed pairs with matching lane labels

Read a decreasing subsequence backwards. Reversal preserves the
lane at every index, so both sides are increasing with identical
lane labels on paired ports. Injectivity of the port map rules out
any further pairs meeting the selected positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

private theorem sort_lane {k w : ℕ} (p : Fin (8*k) → Fin w)
    (trend : StrictMono p ∨ StrictAnti p) :
    ∃ a : Fin (8*k) → Fin w, StrictMono a ∧
      ∀ l y, (∃ i, lane k i = l ∧ a i = y) ↔ ∃ i, lane k i = l ∧ p i = y := by
  rcases trend with up | down
  · exact ⟨p, up, fun _ _ ↦ Iff.rfl⟩
  refine ⟨fun i ↦ p i.rev, fun _ _ lt ↦ down (Fin.rev_lt_rev.mpr lt), ?_⟩
  intro l y
  constructor
  · rintro ⟨i, label, eq⟩
    exact ⟨i.rev, (lane_rev i).trans label, eq⟩
  rintro ⟨i, label, eq⟩
  exact ⟨i.rev, (lane_rev i).trans label, by simpa using eq⟩

theorem mixedOrder : MixedOrder := by
  intro k pos
  refine ⟨(8*k-1)*(8*k-1)+1, ?_⟩
  intro m w M big
  obtain ⟨p, inj, port, label⟩ := MixedOrder.positions M
  obtain ⟨g, trend⟩ := MixedOrder.ordered (n := 8*k) p inj (by omega)
    (by rw [Fintype.card_coe]; exact big)
  choose a mono same using fun d ↦ sort_lane (p d ∘ g) (trend d)
  have occurs (j : Fin m) (b : Bool) (l : ℕ) :
      inLane a l (M (j, b)) ↔ ∃ i, lane k i = l ∧ (g i).val = j := by
    unfold inLane
    rw [same]
    constructor
    · rintro ⟨i, laneEq, posEq⟩
      obtain ⟨c, eq⟩ := port (M (j, b)).1 (g i)
      have hit : M ((g i).val, c) = M (j, b) := eq.trans (Prod.ext rfl posEq)
      exact ⟨i, laneEq, congrArg Prod.fst (M.injective hit)⟩
    rintro ⟨i, laneEq, rfl⟩
    exact ⟨i, laneEq, label _ _⟩
  refine ⟨a, mono, ?_, fun j l ↦ (occurs j false l).trans (occurs j true l).symm⟩
  intro d i
  obtain ⟨j, _, eq⟩ := (same d (lane k i) (a d i)).mp ⟨i, rfl, rfl⟩
  obtain ⟨b, hb⟩ := port d (g j)
  exact ⟨((g j).val, b), hb.trans (Prod.ext rfl eq)⟩

end GroupOptimization.GeneralDeltaIP.Flow
