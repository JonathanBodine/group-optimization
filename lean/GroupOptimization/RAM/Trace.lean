import GroupOptimization.LP.Core

/-!
# Extending a successful scalar RAM trace to a uniform number of steps

Only the fixed program and the start state are used to define the
trajectory. A certificate that a trace halts makes the extra steps
identities. Every active step of this trajectory has a genuine successor.
-/

namespace GroupOptimization.GroupSFM.RAMSim

open OAI.Optimization.LinearProgramming.RAM

abbrev Registers := State ℚ

/-- We will use this total extension only along certified traces. -/
def advance (p : Program) (s : Registers) : Registers :=
  (step p s).getD s

def orbit (p : Program) (s : Registers) : ℕ → Registers
  | 0 => s
  | n + 1 => advance p (orbit p s n)

/-- An active instruction cannot fail. In particular, a division
by zero does not count as a stopped computation. -/
def Ready (p : Program) (s : Registers) : Prop :=
  s.output = none → ∃ t, step p s = some t

variable {p : Program} {s t : Registers} {k : ℕ} {r : Fin (k+1) → Registers}

theorem fetch (he : step p s = some t) :
    s.output = none ∧ ∃ i, p[s.pc]? = some i ∧ execInstr i s = some t := by
  unfold step at he
  split at he
  · rename_i i h e
    exact ⟨h, i, e, he⟩
  contradiction

theorem stopped (h : s.output ≠ none) : advance p s = s := by
  have hs : step p s = none := by unfold step; split <;> simp_all
  rw [advance, hs]
  rfl

theorem reaches (h : Trace p s k r) (j : Fin (k+1)) : orbit p s j.val = r j := by
  induction j using Fin.induction with
  | zero => exact h.1.symm
  | succ i ih =>
    change orbit p s (i.val + 1) = _
    rw [orbit, advance, show orbit p s i.val = _ from ih, h.2 i]
    rfl

theorem padded (h : Trace p s k r) (hh : (r (Fin.last k)).output ≠ none)
    {n : ℕ} (hn : k ≤ n) : orbit p s n = r (Fin.last k) := by
  induction n, hn using Nat.le_induction with
  | base => exact reaches h (Fin.last k)
  | succ n _ ih => rw [orbit, ih, stopped hh]

theorem ready (h : Trace p s k r) (hh : (r (Fin.last k)).output ≠ none) (n : ℕ) :
    Ready p (orbit p s n) := by
  rcases lt_or_ge n k with hn | hn
  · have he := h.2 ⟨n, hn⟩
    rw [show orbit p s n = _ from reaches h (Fin.castSucc ⟨n, hn⟩)]
    exact fun _ ↦ ⟨_, he⟩
  rw [padded h hh hn]
  exact fun hbad ↦ (hh hbad).elim

theorem scalar (h : Trace p s k r) (hh : (r (Fin.last k)).output ≠ none) {B : ℕ}
    (hb : ∀ i, scalarBound B (r i)) (n : ℕ) : scalarBound B (orbit p s n) := by
  rcases lt_or_ge n k with hn | hn
  · rw [show orbit p s n = _ from reaches h (Fin.castSucc ⟨n, hn⟩)]
    exact hb _
  rw [padded h hh hn]
  exact hb _

theorem start_bound {m d : ℕ} {xs : List ℚ} {j : ℕ} :
    (start [m, d] xs).index j ≤ m + d := by
  cases j with
  | zero => exact Nat.le_add_right ..
  | succ j =>
    cases j with
    | zero => exact Nat.le_add_left ..
    | succ j => exact Nat.zero_le _

end GroupOptimization.GroupSFM.RAMSim
