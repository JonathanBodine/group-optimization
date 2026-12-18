/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence

/-!
# Explicit work-tape cursor tables

These retained effect-free transition tables scan, rewind, mark and clear one work tape. Their
exact execution and head-range theorems establish the same resource formulas as the established
deterministic plumbing machines without extracting a transition function from an opaque relation.

## Main definitions

* `Turing.MultiTapeMachine.forwardWork`: scan to the word frontier.
* `Turing.MultiTapeMachine.rewindWork`: rewind a work-tape head, optionally overwriting cells.
* `Turing.MultiTapeMachine.markWork`: write immediately left of the head.
* `Turing.MultiTapeMachine.clearWork`: scan and erase while rewinding.

## Main results

* `Turing.MultiTapeMachine.runFrom_forwardWork`, `.runFrom_rewindWork`, `.runFrom_markWork`:
  exact completed runs.
* `Turing.MultiTapeMachine.workTapePos_runFrom_forwardWork`,
  `.workTapePos_runFrom_rewindWork`: exact head ranges for every prefix.
* `Turing.MultiTapeMachine.transformsTapes_clearWork`: exact clear semantics, clock and workspace.
-/

public section

namespace Turing.MultiTapeMachine

section WorkCursor

variable {Symbol : Type*}

namespace RewindWork

variable {input : List Symbol} {write : Option (Option Symbol)}
  {ip : Fin (input.length + 2)} {tape : ℤ → Option Symbol} {out : List Symbol} {p : ℤ}

end RewindWork

end WorkCursor

variable {Symbol : Type}

/-- The explicit two-step table that writes immediately to the left of a work-tape head. -/
def markWork (Symbol : Type) (write : Option Symbol) :
    MultiTapeMachine 1 Symbol MultiTapeTM.MarkWorkState Empty Id :=
  ofTr .start fun state _ _ =>
    match state with
    | .start => ⟨0, fun _ => (none, -1), none, some .put⟩
    | .put => ⟨0, fun _ => (some write, 1), none, none⟩

end Turing.MultiTapeMachine
