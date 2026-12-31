import GeneralDeltaChallenges.BorderArcs
import GeneralDeltaIP.BorderBand.Basic
import GeneralDeltaIP.BorderSilence.Basic

/-! # A circuit repeated over two periods is silent -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Function
open scoped Classical

theorem bandZero : BandZero := bandZero_of_differences difference last total

variable {R S T : Type} [Fintype R] {B : Band R R S T} {p : Equiv.Perm R}

private theorem rise_eval (c : circuit B p) (x : Bits R) (j : R) :
    evaluate (rise B) x j = x j := by
  simp [evaluate, c.1]

private theorem fall_eval (c : circuit B p) (x : Bits R) (j : R) :
    evaluate (fall B) x j = x (p j) := by
  simp [evaluate, c.2]

private theorem next_slice (c : circuit B p) {n : ℕ} (x : Bits (Fin n × R))
    (same : ∀ i j, slice (evaluate (tile B n).entry x) i =
      slice (evaluate (tile B n).entry x) j) (i : ℕ) (hi : i+1 < n) (j : R) :
    slice x ⟨i+1,hi⟩ (p j) = slice x ⟨i,by omega⟩ j := by
  cases n with
  | zero => omega
  | succ n =>
    let a : Fin n := ⟨i,by omega⟩
    have h := congrFun (difference B x a) j
    rw [same a.castSucc a.succ, Pi.add_apply, Pi.add_apply, rise_eval c, fall_eval c,
      CharTwo.add_self_eq_zero] at h
    exact add_left_cancel (h.symm.trans (CharTwo.add_self_eq_zero (slice x a.castSucc j)).symm)

private theorem iterate_slice (c : circuit B p) {n : ℕ} (x : Bits (Fin n × R))
    (same : ∀ i j, slice (evaluate (tile B n).entry x) i =
      slice (evaluate (tile B n).entry x) j) (i k : ℕ) (hi : i+k < n) (j : R) :
    slice x ⟨i+k,hi⟩ (p^[k] j) = slice x ⟨i,by omega⟩ j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (next_slice c x same (i+k) hi _).trans (ih (by omega))

theorem circuitZero : CircuitZero := by
  intro R S T _ _ B p k pos period c
  apply bandZero B (k+k) (by omega) rfl
  · intro x hx
    funext j
    exact (rise_eval c x j).symm.trans (congrFun hx j)
  intro x same
  have half (i : Fin k) : slice x (Fin.natAdd k i) = slice x (Fin.castAdd k i) := by
    funext j
    have h := iterate_slice c x same i.val k (by omega) j
    have idx : (⟨i.val+k,by omega⟩ : Fin (k+k)) = Fin.natAdd k i :=
      Fin.ext (Nat.add_comm i.val k)
    rw [period j, idx] at h
    exact h
  rw [Fin.sum_univ_add]
  simp_rw [half]
  exact CharTwo.add_self_eq_zero _

end GroupOptimization.GeneralDeltaIP.Border
