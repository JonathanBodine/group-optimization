import GeneralDeltaChallenges.PairDualBase
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.MatesBase.Results

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Mates Signal Relations Binary
open scoped Classical

theorem selfDual : SelfDual := by
  intro n M
  let D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := delta M
      map_add' := by
        intro x y
        funext i
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro r x
        funext i
        exact (smul_add r (x i) (x (M.mate i))).symm }
  refine ⟨D, fun _ ↦ rfl, ?_⟩
  have fixed (x) : x ∈ LinearMap.ker D ↔ ∀ i, x i = x (M.mate i) := by
    have bit : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i ↦ bit _ _
  have adjoint (x y) : D x ⬝ᵥ y = x ⬝ᵥ D y := by
    let e : Equiv.Perm (Label n) := ⟨M.mate, M.mate, M.twice, M.twice⟩
    change (x + x ∘ M.mate) ⬝ᵥ y = x ⬝ᵥ (y + y ∘ M.mate)
    rw [add_dotProduct, dotProduct_add]
    apply congrArg (_ + ·)
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    change x (M.mate i) * y i = x (M.mate i) * y (M.mate (M.mate i))
    rw [M.twice]
  apply le_antisymm
  · intro x hx
    apply LinearMap.mem_ker.mpr
    apply dotProduct_eq_zero
    intro y
    have dy : D y ∈ LinearMap.ker D := by
      apply (fixed _).mpr
      intro i
      change y i + y (M.mate i) = y (M.mate i) + y (M.mate (M.mate i))
      rw [M.twice, add_comm]
    exact (adjoint x y).trans ((dotProduct_comm x _).trans (mem_dual.mp hx _ dy))
  · intro x hx
    apply mem_dual.mpr
    intro y hy
    let z : Bits (Label n) := fun i ↦ if primary M i then y i else 0
    have yz : D z = y := by
      funext i
      change z i + z (M.mate i) = y i
      by_cases h : primary M i <;> simp [z, (firstSide M).1 i, h, ← (fixed y).mp hy i]
    rw [← yz, adjoint, LinearMap.mem_ker.mp hx, dotProduct_zero]

end GroupOptimization.GeneralDeltaIP.PairDual
