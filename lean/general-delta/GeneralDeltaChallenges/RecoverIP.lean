import GeneralDeltaChallenges.RecoverGraph
import GeneralDeltaChallenges.GraphNearby
import GeneralDeltaChallenges.OddProgram

/-! # From binary graph recovery to the original integer program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

open Gain.Reading Saturation Actual

def ColumnCode : Prop :=
  ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {I : Ω → Instance},
    SP E (fun i ↦ (I i).input) → (∀ i, (I i).Promised D) →
    ∃ A : ∀ i, Matrix (Fin (I i).n) (Fin (I i).m) (ZMod 2),
      SP E (fun i ↦ matrix (A i)) ∧
        ∀ i, space (A i) = modTwo (readings ℚ (I i).A)

def NearIP : Prop :=
  ∀ b k, At b k → ∀ D, 0 < D →
    SolvesOn fun I ↦ I.Promised D ∧ near (modTwo (readings ℚ I.A)) b

def GraphicIP : Prop :=
  ∀ D, 0 < D →
    SolvesOn fun I ↦ I.Promised D ∧ IsGraphic (modTwo (readings ℚ I.A))

end GroupOptimization.GeneralDeltaIP.RecoverGraph
