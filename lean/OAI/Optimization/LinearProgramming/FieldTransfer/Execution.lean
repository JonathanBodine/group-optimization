import GroupOptimization.LP.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Logic.Function.Basic

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace FieldTransfer

variable {K : Type*}

open OAI.Optimization.LinearProgramming.RAM

variable {K L : Type*} [Field K] [Field L]

variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

/-- Run exactly the requested number of instructions. An illegal instruction,
or an early halt followed by a request for another step, gives no result. -/
def runExactly (program : Program) (s : State K) : Nat → Option (State K)
  | 0 => some s
  | n + 1 => (runExactly program s n).bind (step program)

theorem runExactly_succ_first (p : Program) (s : State K) (n : Nat) :
    runExactly p s (n + 1) = (step p s).bind (fun t => runExactly p t n) := by
  induction n with
  | zero =>
    simp only [runExactly, Option.bind_some]
    cases step p s <;> rfl
  | succ n ih =>
    change (runExactly p s (n+1)).bind (step p) = _
    rw [ih]
    cases step p s <;> rfl

theorem runExactly_of_trace {p : Program} {s : State K} {k : Nat}
    {t : Fin (k + 1) → State K} (h : Trace p s k t) (i : Fin (k + 1)) :
    runExactly p s i.val = some (t i) := by
  induction i using Fin.induction with
  | zero => exact congrArg some h.1.symm
  | succ i hi =>
    change (runExactly p s i.castSucc.val).bind (step p) = _
    rw [hi]
    exact h.2 i

private theorem prefix_succeeds {p : Program} {s z : State K} {k : Nat}
    (h : runExactly p s k = some z) (i : Nat) (hi : i ≤ k) :
    ∃ y, runExactly p s i = some y := by
  induction k generalizing z i with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    exact ⟨s, this ▸ rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with he | hlt
    · exact ⟨z, he ▸ h⟩
    · change (runExactly p s k).bind (step p) = some z at h
      cases hk : runExactly p s k with
      | none => simp [hk] at h
      | some y => exact ih hk i (Nat.le_of_lt_succ hlt)

theorem runExactly_iff_trace {p : Program} {s z : State K} (k : Nat) :
    runExactly p s k = some z ↔
      ∃ t : Fin (k + 1) → State K, Trace p s k t ∧ t (Fin.last k) = z := by
  constructor
  · intro hz
    let t (i : Fin (k+1)) := (runExactly p s i.val).getD s
    have ht (i : Fin (k+1)) : runExactly p s i.val = some (t i) := by
      obtain ⟨y, hy⟩ := prefix_succeeds hz i (Nat.le_of_lt_succ i.isLt)
      simp [t, hy]
    refine ⟨t, ⟨rfl, fun i => ?_⟩, ?_⟩
    · have hs := ht i.succ
      change (runExactly p s i.castSucc.val).bind (step p) = _ at hs
      rw [ht i.castSucc] at hs
      exact hs
    · simp [t, hz]
  · rintro ⟨t, h, rfl⟩
    exact runExactly_of_trace h (Fin.last k)

end FieldTransfer
end LinearProgramming
end Optimization
end OAI
