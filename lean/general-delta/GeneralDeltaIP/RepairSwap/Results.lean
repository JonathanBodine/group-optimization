import GeneralDeltaChallenges.RepairLift
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairBasics.Results

/-! # Pivoting a chart on a nonzero entry of a unit word -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations
open scoped Classical

/-- The pivot row is unchanged. Every other new unit word is an old unit
word, possibly with the pivot row added. -/
theorem swapFrame : SwapFrame := by
  intro I _ V B basis i hi x rel j hj nz
  let C := insert j (B \ {i})
  have one : x i = 1 := by simp [rel.2 i hi]
  have pivot : x j = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
  have off (a) (ha : a ∈ B) (ne : a ≠ i) : x a = 0 := (rel.2 a ha).trans (ite_eq_right ne)
  have detect : sees V C := by
    intro y hy zero
    have agree : y = y i • x := by
      apply basis.1.agree hy (V.smul_mem _ rel.1)
      intro a ha
      by_cases eq : a = i
      · simp [eq, one]
      simp [zero a (Or.inr ⟨ha, eq⟩), off a ha eq]
    have atJ := congrFun agree j
    simp only [zero j (Set.mem_insert _ _), Pi.smul_apply, smul_eq_mul, pivot, mul_one] at atJ
    simpa only [← atJ, zero_smul] using agree
  have free : onto V C := by
    have card : C.ncard = B.ncard := by
      have fresh : j ∉ B \ {i} := fun hit ↦ hj hit.1
      rw [show C = insert j (B \ {i}) from rfl, Set.ncard_insert_of_notMem fresh,
        Set.ncard_sdiff_singleton_add_one hi]
    apply (rankRules V C).2.1.mpr
    rw [(rankRules V C).1.mp detect, card, ← (rankRules V B).2.1.mp basis.2,
      (rankRules V B).1.mp basis.1]
  refine ⟨⟨detect, free⟩, ?_⟩
  rintro k (rfl | ⟨hk, ne⟩) y hy
  · left
    apply detect.agree hy.1 rel.1
    rintro a (rfl | ⟨ha, diff⟩)
    · simp [hy.2 _ (Set.mem_insert _ _), pivot]
    have aj : a ≠ k := fun eq ↦ hj (eq ▸ ha)
    exact (hy.2 a (Or.inr ⟨ha, diff⟩)).trans ((ite_eq_right aj).trans (off a ha diff).symm)
  right
  have diff : i ≠ k := Ne.symm (show k ≠ i from ne)
  by_cases zero : y i = 0
  · left
    refine ⟨hy.1, fun a ha ↦ ?_⟩
    by_cases eq : a = i
    · simp [eq, zero, diff]
    exact hy.2 a (Or.inr ⟨ha, eq⟩)
  right
  refine ⟨V.add_mem hy.1 rel.1, fun a ha ↦ ?_⟩
  by_cases eq : a = i
  · rw [eq, Pi.add_apply, one, ite_eq_right diff]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a + 1 = 0) _ zero
  rw [Pi.add_apply, off a ha eq, add_zero]
  exact hy.2 a (Or.inr ⟨ha, eq⟩)

end GroupOptimization.GeneralDeltaIP.PairRepair
