/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer

/-! # Zero-workspace word machines

Shared finite-state programs and their word semantics, independent of resource facades.
-/

public section
namespace Turing.MultiTapeTM.Internal.WordMachines

/-- Emit one mapped bit per input symbol. -/
@[expose] def mapT (f : Bool → Bool) : Transducer Bool Unit :=
  ⟨(), fun _ b => ((), [f b]), fun _ => [], by simp, by simp⟩

/-- The map machine emits exactly the mapped word. -/
theorem mapT_run (f : Bool → Bool) (l : List Bool) :
    (mapT f).run () l = l.map f := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [mapT, Transducer.run] using congrArg (List.cons (f b)) ih

end Turing.MultiTapeTM.Internal.WordMachines
