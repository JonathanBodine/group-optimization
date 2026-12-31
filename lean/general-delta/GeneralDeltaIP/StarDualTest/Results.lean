import GeneralDeltaChallenges.StarTest
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Cap.Presentation

/-! # Dual and projected tests for rational star rows -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Matrix Binary
open scoped Classical

theorem testSpan : TestSpan := by
  intro N r H O e f b
  let W := Submodule.span ℚ (Set.range (cutCols O H).row)
  let read := (overQ H)ᵀ.mulVecLin
  have range : Cap.rowSpace H = LinearMap.range read := Cap.rowSpace_eq_range H
  have orth (u : Fin r → ℚ) : u ∈ dual W ↔ ∀ i ∈ O, read u i = 0 := by
    constructor
    · intro h i hi
      have hz := mem_dual.mp h _ (Submodule.subset_span ⟨i,rfl⟩)
      change (if i ∈ O then (overQ H).col i else 0) ⬝ᵥ u = 0 at hz
      rw [ite_eq_left hi] at hz
      exact hz
    intro h v hv
    have le : W ≤ LinearMap.ker (dotProductBilin ℚ ℚ u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      change u ⬝ᵥ (if i ∈ O then (overQ H).col i else 0) = 0
      rw [dotProduct_comm]
      split
      · exact h i ‹_›
      · exact zero_dotProduct _
    exact (dotProduct_comm v u).trans (LinearMap.mem_ker.mp (le hv))
  have evaluate (u : Fin r → ℚ) : u ⬝ᵥ checkVec H e f b = 0 ↔
      read u e = if b then -read u f else read u f := by
    rw [checkVec,dotProduct_comm,sub_dotProduct,sub_eq_zero]
    cases b
    · rfl
    simp only [ite_true,neg_dotProduct]
    rfl
  change test H O e f b ↔ checkVec H e f b ∈ W
  rw [← dual_dual W,mem_dual]
  constructor
  · intro h u hu
    apply (evaluate u).mpr
    exact h (read u) ⟨range.symm ▸ LinearMap.mem_range_self read u,(orth u).mp hu⟩
  intro h x hx
  obtain ⟨mem,off⟩ := hx
  rw [range] at mem
  obtain ⟨u,rfl⟩ := mem
  exact (evaluate u).mp (h u ((orth u).mpr off))

theorem checkProjection : CheckProjection := by
  intro N r H Y x
  let mask : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := clip Y
      map_add' := by
        intro u v
        funext i
        by_cases h : i ∈ Y <;> simp [clip,h]
      map_smul' := by
        intro a u
        funext i
        by_cases h : i ∈ Y <;> simp [clip,h] }
  have span : (Cap.rowSpace H).map mask = Submodule.span ℚ (Set.range (cutRows Y H).row) := by
    rw [Cap.rowSpace,Submodule.map_span,← Set.range_comp]
    rfl
  rw [← span,Submodule.mem_map,mem_project]
  constructor
  · rintro ⟨u,hu,same⟩
    refine ⟨u,hu,?_⟩
    change clip Y u = clip Y x
    funext i
    by_cases h : i ∈ Y
    · simpa [clip,h] using congrFun same ⟨i,h⟩
    simp [clip,h]
  rintro ⟨u,hu,same⟩
  change clip Y u = clip Y x at same
  refine ⟨u,hu,?_⟩
  funext i
  simpa [clip,i.property] using congrFun same i.val

end GroupOptimization.GeneralDeltaIP.StarCode
