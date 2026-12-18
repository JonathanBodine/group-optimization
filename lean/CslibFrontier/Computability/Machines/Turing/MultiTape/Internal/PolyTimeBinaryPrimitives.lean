/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Karn Seth
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelReverse
public import CslibFrontier.Foundations.Data.List.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
public import CslibFrontier.Foundations.Data.Fin.Tuple
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Tactic.EncLen
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison

/-!
# Direct polynomial-time binary arithmetic

Addition and comparison are the linear zip-transducer certificates of `BinaryAddition` and
`BinaryComparison`.
Multiplication weakens the cubic-time schoolbook certificate `ComputableInO.natMul`.
-/

public section
namespace Turing.MultiTapeTM
open Cslib

namespace ComputableInPolyTime

/-- Addition of binary naturals, from the linear zip-transducer certificate
`Turing.MultiTapeTM.computableInTimeAndSpace_natAdd`.
Compose this certificate with the producers' `.prod` certificate. Global automatic addition
remains separate from this named rule, since an unconstrained intermediate encoding can select
a binary branch where a surrounding computation needs a unary size. -/
theorem binary_add : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
    (encPair encNat encNat) encNat :=
  ComputableInO.natAdd.computableInPolyTime
    (PolyBounded.of_forall_le 1 2 (fun _ => by simp))
    (PolyBounded.of_forall_le 1 1 (fun _ => by simp))

/-- Multiply computed binary values, fixing their intermediate encodings for proof search. -/
theorem binary_mul' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encNat)
    (hright : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => left a * right a) input encNat :=
  (ComputableInO.natMul.computableInPolyTime (PolyBounded.of_forall_le 1 3 fun _ => by simp)
    (PolyBounded.of_forall_le 1 1 fun _ => by simp)).comp (hleft.prod hright)

/-- Non-strict binary comparison, from the linear zip-transducer certificate
`Turing.MultiTapeTM.computableInTimeAndSpace_natLe`. Automatic composition uses the
computed-operand rule `binary_le'`. -/
theorem binary_le : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (encPair encNat encNat) encBool :=
  (ComputableInO.of_linear ComputableInDegree.natLe).computableInPolyTime
    (PolyBounded.of_forall_le 1 1 (fun _ => by simp))
    (PolyBounded.of_forall_le 1 1 (fun _ => by simp))

end ComputableInPolyTime
end Turing.MultiTapeTM
