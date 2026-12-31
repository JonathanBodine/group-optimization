import GeneralDeltaChallenges.DeviceSplit
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.Binary.Duality

/-! # Recovering independent blocks from coloured equations -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Matrix Binary Function
open scoped Classical

private theorem dot_block {E C : Type} [Fintype E] {t : E → C} {i : C}
    {x : Bits E} (sub : support x ⊆ t ⁻¹' {i}) (A : Set C) (y : Bits E) :
    x ⬝ᵥ (t ⁻¹' A).indicator y = if i ∈ A then x ⬝ᵥ y else 0 := by
  have eq (e) (ne : x e ≠ 0) : t e = i := sub ne
  by_cases hit : i ∈ A
  · rw [ite_eq_left hit]
    apply Finset.sum_congr rfl
    intro e _
    by_cases zero : x e = 0
    · rw [zero,zero_mul,zero_mul]
    simp [eq e zero,hit]
  rw [ite_eq_right hit]
  apply Finset.sum_eq_zero
  intro e _
  by_cases zero : x e = 0
  · rw [zero,zero_mul]
  simp [eq e zero,hit]

theorem colourBlocks : ColourBlocks := by
  intro E M C _ _ _ t s Y f colour ind
  suffices both : ∀ A : Set C, ∀ y ∈ Y, (t ⁻¹' A).indicator y ∈ Y ∧
      f ((t ⁻¹' A).indicator y) = (s ⁻¹' A).indicator (f y) from
    ⟨fun A y hy ↦ (both A y hy).1,fun A y hy ↦ (both A y hy).2⟩
  intro A y hy
  obtain ⟨v,hv,eq⟩ := ind A _ (show f y ∈ Y.map f from ⟨y,hy,rfl⟩)
  let z := (t ⁻¹' A).indicator y
  have ann : equations Y f ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) (z-v)) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
    intro x hx
    apply LinearMap.mem_ker.mpr
    change (z-v) ⬝ᵥ x = 0
    rw [dotProduct_comm,dotProduct_sub,sub_eq_zero]
    obtain ⟨⟨i,sub⟩,zero|⟨j,read,hit⟩⟩ := colour x hx
    · rw [dot_block sub A y,zero y hy,zero v hv,ite_self]
    rw [dot_block hit A y,read y hy,read v hv,eq]
    simp [Set.indicator]
  have diff : z - v ∈ Y ⊓ LinearMap.ker f := by
    rw [← dual_dual (Y ⊓ LinearMap.ker f)]
    apply mem_dual.mpr
    intro x hx
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ann hx)
  have same := LinearMap.mem_ker.mp diff.2
  rw [map_sub,sub_eq_zero] at same
  have mem : z ∈ Y := by simpa using Y.add_mem diff.1 hv
  exact ⟨mem,same.trans eq⟩

end GroupOptimization.GeneralDeltaIP.Device
