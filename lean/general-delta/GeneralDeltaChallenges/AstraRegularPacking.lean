import GeneralDeltaChallenges.AstraRegularFano
import GeneralDeltaChallenges.Packing

/-! # Packing without a rational presentation, §5 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations GroupOptimization.GeneralDeltaIP.Flag

/-- The literal product of t copies of W. -/
def power {I : Type} (W : Space I) (t : ℕ) : Space (Fin t × I) :=
  ⨅ j : Fin t, W.comap (Replication.read (ZMod 2) (Prod.mk j))

/-- 5.5, with an arbitrary nonregular factor. -/
def Lipschitz : Prop :=
  Paper.S2.FlagStability ∧ LowerBound ∧ ¬ Regular fano ∧
  ∀ {I : Type} [Fintype I] (W : Space I) (t : ℕ), ¬ Regular W →
    (t+1)/2 ≤ regularDistance (power W t)

/-- 5.10, using the more general arbitrary-summands test. -/
def Exclusion : Prop :=
  PackingBound ∧ FanoObstruction ∧
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (D : ℕ), Cap.rho L ≤ D →
      Triangular.tau (Saturation.modTwo L) ≤ Nat.log 2 D

/-- The same lower estimate holds for arbitrary nonregular summands,
including mixed sequences of Fano and dual Fano planes. -/
def PackingBelow : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (W : Space I) (t : ℕ),
    HasMinor U W → NonregularSum W t → t ≤ nonregularity U

def threshold (t : ℕ) := 2 * (2^12 + 1)^(2^12 * (3*t-3) + 1)

/-- 5.11. Identical factors even in the converse. -/
def LayerPacking : Prop :=
  PackingBelow ∧ FanoObstruction ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (t : ℕ), 1 ≤ t → threshold t ≤ nonregularity U →
      HasMinor U (power fano t) ∨ HasMinor U (power (dual fano) t)

end GroupOptimization.GeneralDeltaIP.Astra.Regular
