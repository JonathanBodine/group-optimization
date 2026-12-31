import GeneralDeltaChallenges.Regularity

/-! # Binary rank error versus distance to regularity

The structural comparison of 50ebfa2a14f2a9af. A comparison space may
have any dimension. The rank-error witness must have the same dimensions
as the input matrix. No algorithm for finding either witness is specified.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RankError

open Binary Matrix

variable {r s : ℕ}

/-- The binary row space of the identity chart with right block `A`. -/
def graph (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    Submodule (ZMod 2) (Fin r ⊕ Fin s → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) A).row)

def error (A : Matrix (Fin r) (Fin s) (ZMod 2)) (T : Matrix (Fin r) (Fin s) ℤ) : ℕ :=
  (A - T.map (Int.castRingHom (ZMod 2))).rank

/-- Minimum binary rank error over integer totally unimodular matrices. -/
def mu (A : Matrix (Fin r) (Fin s) (ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ T : Matrix (Fin r) (Fin s) ℤ, T.IsTotallyUnimodular ∧ error A T = k}

def Comparison : Prop :=
  ∀ {r s : ℕ} (A : Matrix (Fin r) (Fin s) (ZMod 2)),
    regularDistance (graph A) ≤ mu A ∧ mu A ≤ 2 * regularDistance (graph A) ∧
    ∀ W, Regular W → ∃ T : Matrix (Fin r) (Fin s) ℤ, T.IsTotallyUnimodular ∧
      error A T ≤ 2 * distance (graph A) W

end GroupOptimization.GeneralDeltaIP.RankError
