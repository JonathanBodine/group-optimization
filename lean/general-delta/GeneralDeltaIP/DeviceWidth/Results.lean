import GeneralDeltaChallenges.DeviceWidth
import GeneralDeltaIP.GridMany.Results
import GeneralDeltaIP.Pair.Balance
import GeneralDeltaIP.Binary.CutOrder

/-! # Fully linked sets near products on small blocks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations
open scoped Classical

/-- Any union of whole blocks has identical projection and supported section. -/
theorem Product.zero_order {E C : Type} [Fintype E] {U : Space E} {t : E → C}
    (ind : Clique.Independent U t) (A : Set C) : cutOrder U (t ⁻¹' A) = 0 := by
  apply (cutOrder_eq_zero_iff _ _).mpr
  refine le_antisymm (sectionSpace_le_project _ _) ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
  exact mem_sectionSpace.mpr ⟨_,ind A y hy,
    funext fun i ↦ Set.indicator_of_notMem i.property y,
    funext fun i ↦ Set.indicator_of_mem i.property y⟩

/-- A larger fully linked set would force high order even at a cut
balancing the terminals by whole blocks. -/
theorem productWidth : ProductWidth := by
  rintro E _ U b ⟨V,⟨C,_,t,ind,small⟩,dist⟩
  by_contra! high
  obtain ⟨T,size,linked⟩ := Grid.manyTerminals U (6*b+9) (by omega) high
  have marked : Pair.Marked t T 3 := by
    intro c
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard Set.inter_subset_right).trans (small c)
  obtain ⟨A,left,right⟩ := Pair.balance t T 3 marked (by omega)
  have bound := (linked (t ⁻¹' A)).trans (cutOrder_le_add_two_mul_distance U V _)
  rw [Product.zero_order ind,Set.sdiff_eq] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Device
