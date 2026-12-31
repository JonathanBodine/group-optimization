import GeneralDeltaIP.MosaicOrder.Results
import GeneralDeltaIP.MosaicMinority.Results
import GeneralDeltaIP.Grid.Bisection

/-! # The tangle induced by the ordinary edges of a grid minor -/

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Grid Binary

theorem gridTangle : GridTangle := by
  intro E _ U P n f large inj off eq
  have total : 4800 < Nat.card (Edge n) := by
    rw [card_edges]
    exact lt_of_lt_of_le (by decide : 4800 < 2 * (100 * 101))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul large (Nat.succ_le_succ large)))
  refine ⟨?_,?_,?_⟩
  · intro S order
    have bound := (readOrder U P f inj off S).trans order
    rw [eq] at bound
    have cases := minority n _ large bound
    have sum := Set.ncard_add_ncard_compl (f ⁻¹' S)
    rw [small,small,Set.preimage_compl]
    omega
  · intro X Y Z _ _ _ hx hy hz cover
    have count := (Set.ncard_union_le (f ⁻¹' X ∪ f ⁻¹' Y) (f ⁻¹' Z)).trans
      (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add hx hy)) hz)
    rw [← Set.preimage_union,← Set.preimage_union,cover,Set.preimage_univ,
      Set.ncard_univ] at count
    exact total.not_ge count
  intro i
  apply (Set.ncard_le_one_iff_subsingleton.mpr ?_).trans (by decide : 1 ≤ 1600)
  intro a ha b hb
  exact inj ((show f a = i from ha).trans (show f b = i from hb).symm)

end GroupOptimization.GeneralDeltaIP.Mosaic
