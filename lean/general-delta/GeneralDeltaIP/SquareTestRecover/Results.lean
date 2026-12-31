import GeneralDeltaChallenges.SquareTestSpokes
import GeneralDeltaIP.SquareTestFaces.Results
import GeneralDeltaIP.PrefixExtra.Results
import GeneralDeltaIP.CyclicSparse.Results

/-! # Recovering spoke rows from adjacent rim readings -/

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Relations

private theorem slotZero {n : ℕ} (i : Fin (n+1)) : (slot 0 i).val = i.val := by
  simp [(rimLabels.2 0 i).2.2]

theorem recoverTop : RecoverTop := by
  intro n J M
  constructor
  · intro c
    refine ⟨.inr c,?_⟩
    funext i
    simp [prepare,front,PrefixTest.initial,slotZero]
  · intro j i
    change transpose front (M j) (slot 0 i.castSucc) +
      transpose front (M j) (slot 0 i.succ) = M j i.succ.castSucc
    unfold transpose
    rw [← sum_add_distrib, sum_eq_single_of_mem i.succ.castSucc (mem_univ _)]
    · simp [front,slotZero]
    · intro a _ ne
      have eq : i.val < a.val ↔ i.val + 1 < a.val := by
        have neq : a.val ≠ i.val + 1 := fun e ↦ ne (Fin.ext e)
        omega
      simp [front,slotZero,eq,show ∀ x : ZMod 2, x + x = 0 by decide]

theorem restoreEnds : RestoreEnds := by
  intro n k J _ M edited
  let B : Set (Fin (n+2)) := {0, Fin.last (n+1)}
  let p : Fin n → Fin (n+2) := fun i ↦ i.succ.castSucc
  have inj : Function.Injective p := by
    intro i j h
    simpa [p] using h
  have sub : Bᶜ ⊆ Set.range p := by
    intro j hj
    have lo : j.val ≠ 0 := fun e ↦ hj (.inl (Fin.ext e))
    have hi : j.val ≠ n+1 := fun e ↦ hj (.inr (Fin.ext e))
    refine ⟨⟨j.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [p, Fin.val_castSucc, Fin.val_succ]
    omega
  have bound : B.ncard = 2 := by
    apply Set.ncard_pair
    simp [Fin.ext_iff]
  rw [← show k + B.ncard = k + 2 from congrArg (k + ·) bound]
  obtain ⟨V,rank,fit⟩ := edited
  exact PrefixTest.extra M B k (CyclicTest.pullCost M Bᶜ _ p k inj sub
    (fun j i _ ↦ (recoverTop M).2 j i) ⟨V,rank,fun j _ ↦ fit (.inl j) trivial⟩)

end GroupOptimization.GeneralDeltaIP.SquareTest
