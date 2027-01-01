import GeneralDeltaChallenges.Paper3RationalSubwall

/-!
# An orientation test using only rational linear feasibility
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Subwall

variable {I : Type}

/-- A diagonal coordinate multiplier taking every generator of P into Q.
The constraints are linear in x, one for each pairing of a generator of P
and a generator of the annihilator of Q. -/
def Sends (P Q : Submodule ℚ (I → ℚ)) (x : I → ℚ) : Prop :=
  ∀ y ∈ P, x * y ∈ Q

def scalar (s : I → Bool) (i : I) : ℚ := if s i then -1 else 1

def trial (P Q : Submodule ℚ (I → ℚ)) (s : I → Bool) (C : Finset I) :=
  ∃ x, Sends P Q x ∧ ∀ i ∈ C, x i = scalar s i

/-- Resolve the signs in reverse list order, preferring +1 whenever
the fixed signs are feasible in the linear relaxation. -/
def signs (P Q : Submodule ℚ (I → ℚ)) : List I → I → Bool
  | [] => fun _ ↦ false
  | i :: rest =>
    let s := signs P Q rest
    let t := Function.update s i false
    if trial P Q t (insert i rest.toFinset) then t else Function.update s i true

def orient [Fintype I] (P Q : Submodule ℚ (I → ℚ)) := signs P Q Finset.univ.toList

def OrientationTest : Prop :=
  ∀ {I : Type} [Fintype I] (P Q : Submodule ℚ (I → ℚ)),
    (∃ s, Q = P.map (RationalWall.turn s)) → Q = P.map (RationalWall.turn (orient P Q))

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
