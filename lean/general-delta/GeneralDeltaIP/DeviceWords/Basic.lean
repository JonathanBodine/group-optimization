import GeneralDeltaChallenges.DeviceSlots
import GeneralDeltaIP.CliqueComponents.Split
import GeneralDeltaIP.Pair.Cells
import GeneralDeltaIP.WingCost.Basic

/-! # The component partition of the equations refines the given blocks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Block Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

theorem Words.dot (S : Set E) (x y : Bits E) :
    x ⬝ᵥ S.indicator y = S.indicator x ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

theorem Frame.independent (fr : Frame t s Y f) : Clique.Independent (equations Y f) t := by
  intro S x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  refine ⟨fr.blocks _ _ hy.1,LinearMap.mem_ker.mpr ?_⟩
  rw [fr.blockMap _ y hy.1,LinearMap.mem_ker.mp hy.2]
  simp

theorem componentTags : ComponentTags := by
  intro E M C _ _ _ t s Y f fr
  obtain ⟨tag,ind,comp⟩ := Clique.splitComponents (equations Y f)
  refine ⟨tag,ind,comp,?_,?_⟩
  · intro e
    let S := tag ⁻¹' {tag e}
    let T := t ⁻¹' {t e}
    have closed : Clique.ClosedOn (equations Y f) (S ∩ T) := by
      intro x hx
      have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
        funext i
        by_cases h : i ∈ S <;> simp [Set.indicator,h]
      rw [eq]
      exact ind _ _ (fr.independent _ x hx)
    have eq := (comp e).2.2 _ Set.inter_subset_left ⟨e,rfl,rfl⟩ closed
    exact eq.symm.subset.trans Set.inter_subset_right
  intro x hx e he
  obtain ⟨i,sub⟩ := hx.one_cell ind
  have eq : tag e = i := sub he
  rwa [eq]

end GroupOptimization.GeneralDeltaIP.Device
