import GeneralDeltaChallenges.PortCutErase
import GeneralDeltaIP.DeviceClip.Results

/-! # Rank available to an off-diagonal rectangle after reserving the pivots -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Binary Relations TableEdit Mark Replication Module
open scoped Classical

/-- Reading the retained pivots is onto. The cross rectangle is contained
in its kernel because it uses only the complementary input coordinates. -/
theorem crossRank : CrossRank := by
  intro E I _ _ p f L identity
  let D := p ⁻¹' L
  let r := read (ZMod 2) (fun i : D ↦ p i)
  let U := (LinearMap.range f).map (Device.keep L)
  have pivot (x : Bits I) (i : D) : r (Device.keep L (f x)) i = x i :=
    (Set.indicator_of_mem (show p i ∈ L from i.property) (f x)).trans (identity x i)
  have full : U.map r = ⊤ := by
    apply top_unique
    intro y _
    let x := Function.extend (Subtype.val : D → I) y 0
    exact ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,funext fun i ↦
      (pivot x i).trans (Subtype.val_injective.extend_apply y 0 i)⟩
  have sub : LinearMap.range (cross p f L) ≤ U ⊓ LinearMap.ker r := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,⟨mask Dᶜ x,rfl⟩,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact (pivot (mask Dᶜ x) i).trans
      (Set.indicator_of_notMem (show i.val ∉ Dᶜ from fun h ↦ h i.property) x)
  have rank := finrank_map_add_finrank_inf_ker U r
  rw [full,finrank_top,finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at rank
  rw [rk,← Device.finrank_keep,add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans_eq rank

end GroupOptimization.GeneralDeltaIP.PortCut
