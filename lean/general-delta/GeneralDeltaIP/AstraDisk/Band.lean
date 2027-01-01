import GeneralDeltaChallenges.AstraDiskBand
import GeneralDeltaIP.BorderArcs.Results
import GeneralDeltaIP.BorderDiagonal.Results

/-! # Homogeneous Toeplitz responses from the geometric sum -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Border Module

theorem bracketing : Bracketing := by
  intro R C S T B i j
  exact (by decide : ∀ x y z : ZMod 2, y ≠ z →
    (x + y = 1 ↔ x = z) ∧ (x + z = 1 ↔ x = y)) (B.middle.entry i j) _ _


theorem toeplitz : Toeplitz := by
  intro R S T _ _ B Q t pos inj step total
  obtain _|n := t
  · omega
  apply bandZero B _ pos rfl inj
  intro x same
  let y := fun i ↦ evaluate (rise B) (slice x i)
  have recu (i : Fin n) : y i.castSucc = Q (y i.succ) := by
    have eq := difference B x i
    dsimp only at eq
    rw [same i.castSucc i.succ] at eq
    unfold y
    rw [step]
    funext j
    exact (by decide : ∀ a b c : ZMod 2, a + a = b + c → b = c) _ _ _ (congrFun eq j)
  have rev (j : Fin (n+1)) : y j.rev = (Q ^ j.val) (y (Fin.last n)) := by
    induction j using Fin.induction with
    | zero => rw [Fin.rev_zero,Fin.val_zero,pow_zero,one_apply_eq_self]
    | succ i ih =>
      rw [Fin.rev_castSucc,Fin.val_castSucc] at ih
      rw [Fin.rev_succ,recu,ih,Fin.val_succ,pow_succ',mul_apply_eq_comp]
  have sums : ∑ i, y i = 0 := by
    rw [← Equiv.sum_comp Fin.revPerm y]
    change (∑ i : Fin (n+1), y i.rev) = 0
    simp_rw [rev]
    rw [← LinearMap.sum_apply,total,LinearMap.zero_apply]
  apply inj
  rw [← sums]
  funext j
  simp only [evaluate, y, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem responses : Responses := ⟨toeplitz,acyclic,ferrers⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
