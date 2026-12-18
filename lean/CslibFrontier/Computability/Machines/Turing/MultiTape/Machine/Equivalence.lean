/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput

/-!
# Effect-free specializations of the common machine

With no oracle channels, an action is exactly an upstream `Turing.Action` and a configuration
is exactly an upstream `Turing.Cfg`. Choosing `Id` or `Set` supplies the deterministic or
nondeterministic transition interface. The conversions preserve each step, including halted
and stuck configurations; there is no clock rescaling or simulation overhead.

## Main definitions

* `Turing.MultiTapeMachine.Action.emptyOracleEquiv`: remove empty communication instructions.
* `Turing.MultiTapeMachine.Config.emptyOracleEquiv`: remove empty communication state.
* `Turing.MultiTapeMachine.ofTr`: build an effect-free machine from an explicit transition
  function.
* `Turing.MultiTapeMachine.rewindInput`: the explicit-transition input rewinder.
* `Turing.MultiTapeTM.toMachine`, `Turing.MultiTapeNTM.toMachine`: embed upstream machines.
* `Turing.MultiTapeMachine.toTM`, `Turing.MultiTapeMachine.toNTM`: recover upstream machines.
* `Turing.MultiTapeMachine.tmEquiv`: equivalence with upstream's deterministic machine type.

## Main results

* `Turing.MultiTapeMachine.step_toTM`: deterministic steps commute with conversion.
* `Turing.MultiTapeMachine.toTM_ofTr`: the explicit constructor recovers the corresponding
  upstream machine without transition extraction.
* `Turing.MultiTapeMachine.runFrom_rewindInput`: exact execution of the explicit input rewinder.
* `Turing.MultiTapeMachine.step_toNTM_iff`: nondeterministic steps commute with conversion.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

namespace MultiTapeMachine

/-- With no channels there are no queries or communication updates. -/
def Action.emptyOracleEquiv : Action k Symbol State Empty ≃ Turing.Action k Symbol State where
  toFun
    | .step action _ _ => action
    | .query oracle _ => oracle.elim
  invFun action := .step action Empty.elim Empty.elim
  left_inv action := by
    cases action with
    | step action symbol move =>
      change Action.step action Empty.elim Empty.elim = Action.step action symbol move
      congr 1 <;> funext oracle <;> exact oracle.elim
    | query oracle _ => exact oracle.elim
  right_inv _ := rfl

/-- Removing empty communication fields from an ordinary step returns its tape action. -/
@[simp]
theorem Action.emptyOracleEquiv_step (action : Turing.Action k Symbol State)
    (querySymbol : Empty → Option Symbol) (answerMove : Empty → SignType) :
    Action.emptyOracleEquiv (.step action querySymbol answerMove) = action :=
  rfl

/-- Recover the deterministic upstream machine from an effect-free transition table. -/
def toTM (machine : MultiTapeMachine k Symbol State Empty Id) : MultiTapeTM k Symbol State :=
  MultiTapeTM.ofTr machine.initial fun state symbol work =>
    Action.emptyOracleEquiv (machine.tr state symbol work Empty.elim)

/-- Build an effect-free deterministic machine from an explicit ordinary transition function.
Unlike `MultiTapeTM.toMachine`, this constructor never extracts a function from a transition
relation. -/
def ofTr (initial : State)
    (transition : State → Option Symbol → (Fin k → Option Symbol) →
      Turing.Action k Symbol State) :
    MultiTapeMachine k Symbol State Empty Id where
  initial := initial
  tr state symbol work _ :=
    .step (transition state symbol work) Empty.elim Empty.elim

/-- An explicit ordinary transition is the unique instruction stored by `ofTr`. -/
theorem ofTr_tr (initial : State)
    (transition : State → Option Symbol → (Fin k → Option Symbol) →
      Turing.Action k Symbol State)
    (state : State) (symbol : Option Symbol) (work : Fin k → Option Symbol) :
    (ofTr initial transition).tr state symbol work Empty.elim =
      .step (transition state symbol work) Empty.elim Empty.elim :=
  rfl

namespace RewindInput

variable {input : List Symbol} {tapes : Fin 0 → ℤ → Option Symbol}
  {heads : Fin 0 → ℤ} {out : List Symbol}

end RewindInput

end MultiTapeMachine

end Turing
