module

public import Challenges.DeltaModularIP.BinaryStructure

/-!
# Signed lifts of binary spaces
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.BinaryTools

open Function Module

variable {E : Type}

/-- Lemma B.1 (Signed lifts). U has the dimension of V and contains a vector with entries
in {0, ±1} on the same support as each vector of V. -/
def SignedLift (V : BinarySpace E) (U : RationalSpace E) : Prop :=
  finrank ℚ U = finrank (ZMod 2) V ∧
    ∀ a ∈ V, ∃ h ∈ U, (∀ e, h e ∈ ({0, 1, -1} : Set ℚ)) ∧ support h = support a

end GroupOptimization.DeltaModularIP.BinaryTools
