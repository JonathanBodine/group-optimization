/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `spaceUsed` is the space of a run path since cslib #1133 and #1122
-- vendored: `whileInput` combines `tm` with a test machine through `combine`, as cslib #1151 builds
-- `repeatUntilBlank`

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank

/-!
# Repeating a machine while the input head reads a symbol

`whileInput tm` reads the symbol under the input head and halts if it is blank; otherwise it runs
`tm` and repeats. A body that consumes the input from left to right, leaving the input head after
what it read (`Turing.MultiTapeTM.TransformsTapesAt`), is thus run until the input is used up.

## Main definitions

* `Turing.MultiTapeTM.inputSymbolAt`: the symbol at a position of the input.
* `Turing.MultiTapeTM.WhileInput.inputTest`: the test of the input head.
* `Turing.MultiTapeTM.whileInput`: the loop, `tm` combined with the test.
* `Turing.MultiTapeMachine.whileInput`: the corresponding choice-free explicit transition table.

## Main results

* `Turing.MultiTapeTM.transformsTapesAt_whileInput`: a loop invariant preserved by every round
  gives a specification of `whileInput tm`, with the times of the rounds adding up.
* `Turing.MultiTapeMachine.toTM_whileInput`: forgetting the explicit table recovers the legacy
  loop.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

-- upstream: vendored crei:crei/tidy-universal @9cce4cc7 (unsubmitted)
-- vendored: the two input-head lemmas below, from that revision's `Plumbing/WhileInput`

/-- A move to the left stops at the blank before the input. -/
@[simp] public lemma val_moveInputPos_neg {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p (-1)).val = p.val - 1 := by
  have := val_moveInputPos_eq p (-1)
  simp only [SignType.coe_neg, SignType.coe_one] at this
  omega

/-- A move to the right stops at the blank after the input. -/
@[simp] public lemma val_moveInputPos_pos {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p 1).val = min (p.val + 1) (n + 1) := by
  have := val_moveInputPos_eq p 1
  simp only [SignType.coe_one] at this
  omega

end Turing.MultiTapeTM
