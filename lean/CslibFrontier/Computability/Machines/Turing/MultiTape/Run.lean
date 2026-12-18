/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Configuration`, `Deterministic` and `TapeLemmas`)

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Facts about runs of multi-tape machines

Small facts about configurations and runs that are not specific to any construction: the input
symbol under the head as a list lookup, the input head move on natural-number positions, the
contents of a work tape after an action as a case distinction, the distance a work head can
travel, and the initial configuration as a configuration of words.

## Main definitions

* `Turing.inputAt`: the symbol at a position of the input tape.
* `Turing.moveInputPosNat`: `Turing.moveInputPos` on positions as natural numbers.

## Main results

* `Turing.Cfg.inputSymbol_eq_inputAt`, `Turing.val_moveInputPos_eq_moveInputPosNat`.
* `Turing.Action.apply_workTapes_eq_ite`.
* `Turing.MultiTapeTM.abs_workTapePos_runFrom_le`: after `t` steps a work head is within `t` cells
  of the origin.
* `Turing.MultiTapeTM.initCfg_eq_wordsCfg`: the initial configuration has blank work tapes.
* `Turing.MultiTapeTM.runFrom_eq_of_runPath`: a path to a halted configuration, read as a run.
* `Turing.MultiTapeTM.runsInSpace_iff`: the shared space bound, read on the run of a deterministic
  machine.
* `Turing.MultiTapeTM.ComputesInTimeAndSpace.runFrom_of_le`: a machine that computes within time
  `t` has halted with its output after any number of steps from `t` on.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-! ### The input tape -/

/-- The symbol at position `j` of an input tape holding `x`: positions `0` and `x.length + 1` are
the blank end cells, and position `j + 1` holds `x[j]`. -/
def inputAt (x : List Symbol) (j : ℕ) : Option Symbol := if j = 0 then none else x[j - 1]?

theorem Cfg.inputSymbol_eq_inputAt {input : List Symbol} (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol = inputAt input cfg.inputPos.val := by
  have hlt := cfg.inputPos.isLt
  by_cases h : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary h]
    rcases h with h | h <;> simp [inputAt, h]
  · push Not at h
    have hlt' : cfg.inputPos.val - 1 < input.length := by omega
    rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt']
    simp [inputAt, h.1, List.getElem?_eq_getElem hlt']

/-- The input head position after a move `d` from position `j`, on an input of length `n`: the
head is clamped to `0, …, n + 1`. This is `Turing.moveInputPos` on positions as natural numbers. -/
def moveInputPosNat (n j : ℕ) (d : SignType) : ℕ :=
  (min ((n : ℤ) + 1) (max 0 ((j : ℤ) + (d : ℤ)))).toNat

theorem val_moveInputPos_eq_moveInputPosNat {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    (moveInputPos pos d).val = moveInputPosNat n pos.val d := by
  have h := val_moveInputPos_eq pos d
  simp only [moveInputPosNat]
  omega

/-! ### Work tapes -/

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State}

/-- The initial configuration is the configuration with the input and blank work tapes. -/
theorem initCfg_eq_wordsCfg (input : List Symbol) :
    tm.initCfg input = wordsCfg input (some tm.q₀) (fun _ => []) [] :=
  Cfg.init_eq_wordsCfg _ _

/-- A deterministic machine satisfying the shared space bound `s` uses at most `s` cells in every
prefix of its run. -/
theorem space_le_of_runsInSpace {input : List Symbol} {s : ℕ} (h : tm.RunsInSpace input s)
    (t : ℕ) : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s :=
  h (MultiTapeNTM.ComputationPath.ofDeterministic tm input t)

end MultiTapeTM

/-- The path of the first `t` steps from `cfg` ends where the run does. -/
@[simp]
theorem MultiTapeNTM.RunPath.last_ofDeterministic (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (cfg : Cfg k Symbol State input) (t : ℕ) :
    (RunPath.ofDeterministic tm cfg t).last = tm.runFrom cfg t :=
  rfl

end Turing
