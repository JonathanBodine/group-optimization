import GeneralDeltaIP.MixedOrder.Results
import GeneralDeltaIP.PureOrder.Results

/-! # Selecting lanes from a large number of ports on each line

Every port on a line belongs to a mixed pair or a pure pair on that
line. Each pair contributes at most two ports.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

private theorem side_bound {m w : ℕ} (M : Ports m w) (d : Bool) :
    (sideEnds M d).card ≤ ((mixedEnds M).card + (pureEnds M d).card) * 2 := by
  have sub : sideEnds M d ⊆ (mixedEnds M ∪ pureEnds M d) ×ˢ univ := by
    rintro ⟨j, s⟩ h
    refine mem_product.mpr ⟨mem_union.mpr ?_, mem_univ _⟩
    by_cases same : (M (j, false)).1 = (M (j, true)).1
    · right
      have eq := (mem_filter.mp h).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases s
      · exact ⟨eq, same.symm.trans eq⟩
      exact ⟨same.trans eq, eq⟩
    exact Or.inl (mem_filter.mpr ⟨mem_univ _, same⟩)
  refine (card_le_card sub).trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right _ (card_union_le _ _)

theorem laneSelection : LaneSelection := by
  intro k hk
  obtain ⟨u, mixed⟩ := mixedOrder k hk
  obtain ⟨v, same⟩ := pureOrder k hk
  refine ⟨(u+v)*2, ?_⟩
  intro m w M many
  by_cases large : u ≤ (mixedEnds M).card
  · exact mixed M large
  apply same M
  intro d
  have := (many d).trans (side_bound M d)
  omega

end GroupOptimization.GeneralDeltaIP.Flow
