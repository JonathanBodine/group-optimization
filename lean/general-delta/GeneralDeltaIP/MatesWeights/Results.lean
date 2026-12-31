import GeneralDeltaChallenges.MatesBook
import GeneralDeltaIP.Binary.Duality

/-! # Recording the dual equations at the primary labels -/

namespace GroupOptimization.GeneralDeltaIP.Mates

open Binary Function Relations Signal

theorem weights : Weights := by
  classical
  intro n d M U small
  obtain ⟨e⟩ : Nonempty (↥(dual U) ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  let test : Fin d → ↥(dual U) := extend e id 0
  have all (x : ↥(dual U)) : test (e x) = x := e.injective.extend_apply id 0 x
  let w (i : Label n) : Bits (Fin d) :=
    if hi : primary M i then fun j ↦ (test j).val ⟨i,hi⟩ else 0
  have skip (i) (off : ¬primary M i) : w i = 0 := by simp [w, off]
  refine ⟨w, skip, ?_⟩
  intro y
  have eval (j) : (test j).val ⬝ᵥ (fun i : First M ↦ y i.val) = balance w y j := by
    rw [dotProduct, balance, Finset.sum_apply]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i off
      rw [skip i (fun hi ↦ off ⟨⟨i,hi⟩,rfl⟩), smul_zero, Pi.zero_apply]
    · intro i
      simp [w, i.property, mul_comm]
  constructor
  · intro h
    rw [← dual_dual U]
    apply mem_dual.mpr
    intro x hx
    have eq := eval (e ⟨x,hx⟩)
    rw [all, h] at eq
    exact eq
  · intro h
    funext j
    rw [← eval, dotProduct_comm]
    exact mem_dual.mp (test j).property _ h

end GroupOptimization.GeneralDeltaIP.Mates
