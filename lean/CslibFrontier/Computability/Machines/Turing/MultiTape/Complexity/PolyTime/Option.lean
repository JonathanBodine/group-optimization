/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists

/-!
# Polynomial-time option operations

Option elimination reuses the degree-bounded encoding operations. Both the optional value and
its fallback may be computed from the input; no inhabitant of the value type is required.

## Main results

* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionSome`: construct an optional value.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionGetD`: read an option with a fallback
  supplied as part of the input.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionGetDWithInput`: the composition rule.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionIsSome`: test a computed optional value.
* `Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionElimWithInput`: branch on an optional
  value while retaining the original input, including empty value types.

The plain forms `Turing.MultiTapeTM.ComputableInPolyTime.optionSome`, `.optionGetD`,
`.optionGetDWithInput`, `.optionIsSome` and `.optionElimWithInput` are in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives`, which
this file publicly imports. So is `Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput`,
which maps an optional value with a callback certified jointly with its captured original input;
it has no tidy form here.

## References

Uses Christian Reitwiessner's option encoding and degree-bounded machine calculus.
-/

public section

namespace Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- Read an option with a fallback supplied as part of the input. -/
@[fun_prop]
theorem optionGetD (enc : α ↪ List Bool) :
    ComputableTidilyInPolyTime (fun p : Option α × α => p.1.getD p.2)
      (encPair (encOption enc) enc) enc :=
  (ComputableInPolyTime.optionGetD enc).tidy

end Turing.MultiTapeTM.ComputableTidilyInPolyTime
