/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes


/-!
# Reserving work tapes for effectful machines

Reindexing the source's tapes leaves every additional tape and head unchanged. The construction
uses upstream's configuration embedding and preserves the entire typed execution program, hence
also the joint distribution of configuration and private interpreter state. It requires only that
the choice interpreter commute with mapping; coin draws may be stateful.

## Main definitions

* `Turing.MultiTapeMachine.extendTapes`: run on tapes selected by an embedding.
* `Turing.MultiTapeMachine.Config.embed`: retain arbitrary data on the additional tapes.

## Main results

* `Turing.MultiTapeMachine.runConfigFrom_embed`: reindexing preserves the full clocked program.
* `Turing.MultiTapeMachine.toTM_extendTapes`: agreement with upstream's deterministic compiler.

## References

Adapted from MultiTape/Oracle/ExtendTapes.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8` to the common machine and typed program interface.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

open Cslib

universe u v

variable {k k' : ℕ} {Symbol State Oracle : Type}
  {Choose : Type → Type v} {input : List Symbol}

/-- Reindex a tape action, leaving every additional tape and head untouched. -/
def extendAction (action : Turing.Action k Symbol State) (e : Fin k ↪ Fin k') :
    Turing.Action k' Symbol State where
  inputTape := action.inputTape
  workTapes := fun i => match MultiTapeTM.partialInv e i with
    | some j => action.workTapes j
    | none => (none, 0)
  output := action.output
  state := action.state

/-- Reindex ordinary tapes while retaining communication instructions verbatim. -/
def Action.extendTapes (e : Fin k ↪ Fin k') :
    Action k Symbol State Oracle → Action k' Symbol State Oracle
  | .step action symbol move => .step (extendAction action e) symbol move
  | .query oracle next => .query oracle next

/-- Run on the tapes selected by `e`, preserving all other tapes and every oracle interaction. -/
@[simps! initial] def extendTapes [Functor Choose]
    (machine : MultiTapeMachine k Symbol State Oracle Choose) (e : Fin k ↪ Fin k') :
    MultiTapeMachine k' Symbol State Oracle Choose where
  initial := machine.initial
  tr state symbol work answer :=
    Action.extendTapes e <$> machine.tr state symbol (fun i => work (e i)) answer

end Turing.MultiTapeMachine
