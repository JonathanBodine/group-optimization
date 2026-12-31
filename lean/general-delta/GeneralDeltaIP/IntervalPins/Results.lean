import GeneralDeltaIP.IntervalPins.Bottom
import GeneralDeltaIP.IntervalPins.Reverse

/-!
# Useful pins separating every effective cut

Apply the lower endpoint bound in the original and reversed systems.
Each effective cut contains a pin from the first family and omits a
pin from the second.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset IntervalPins

theorem intervalPins : IntervalPins := by
  intro q
  obtain ⟨k, pins⟩ := bottom q
  refine ⟨k+k, ?_⟩
  intro G V I _ _ _ _ _ size D X Y hx hy xy safeX safeY
  obtain ⟨P, psize, goodP, hitP⟩ := pins size D X Y hx xy safeX
  obtain ⟨Q, qsize, goodQ, hitQ⟩ := pins size (reverse D) Yᶜ Xᶜ
    (mem_reverse.mpr (by simpa using hy)) (compl_subset_compl.mpr xy) (reverse_safe safeY)
  refine ⟨P ∪ Q, (card_union_le _ _).trans (Nat.add_le_add psize qsize), ?_, ?_⟩
  · intro v hv
    exact (mem_union.mp hv).elim (goodP v) fun h ↦ reverse_useful (goodQ v h)
  intro Z hz xz zy eff
  obtain ⟨v, vp, vz⟩ := hitP Z hz xz zy eff
  obtain ⟨w, wq, wz⟩ := hitQ Zᶜ (mem_reverse.mpr (by simpa using hz))
    (compl_subset_compl.mpr zy) (compl_subset_compl.mpr xz)
    (show D.Effective (Zᶜ)ᶜ by simpa using eff)
  exact ⟨v, mem_union_left _ vp, w, mem_union_right _ wq, vz, mem_compl.mp wz⟩

end GroupOptimization.GeneralDeltaIP.Packing
