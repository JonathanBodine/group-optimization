import GeneralDeltaChallenges.PortTagged
import GeneralDeltaChallenges.PortEncode

/-! # Computing a complete private block from its two rational spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {r n : ℕ}

def realizes (B : Board (Fin n) r) (Q P : Submodule ℚ (Fin n → ℚ)) :=
  B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P

def ready (Q P : Submodule ℚ (Fin n → ℚ)) :=
  cleanPair Q P ∧ tagged (modTwo Q) (modTwo P)

def Align : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r q p : Ω → ℕ}
    {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
    {U : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
    {V : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ integral (A i)) →
    SP E (fun i ↦ .integerMatrix (U i)) → SP E (fun i ↦ .integerMatrix (V i)) →
    (∀ i, (A i).signed ∧ (A i).reduce.valid ∧ cleanPair (Cap.rowSpace (U i)) (Cap.rowSpace (V i)) ∧
      (A i).reduce.spans (modTwo (Cap.rowSpace (U i))) (modTwo (Cap.rowSpace (V i)))) →
    ∃ B : ∀ i, Board (Fin (n i)) (r i), SP E (fun i ↦ boardData (B i)) ∧
      ∀ i, realizes (B i) (Cap.rowSpace (U i)) (Cap.rowSpace (V i))

def BlockProgram : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n q p : Ω → ℕ}
    {U : ∀ i, Matrix (Fin (q i)) (Fin (n i)) ℤ}
    {V : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ .idx (n i)) →
    BitData src (fun i ↦ .integerMatrix (U i)) → BitData src (fun i ↦ .integerMatrix (V i)) →
    (∀ i, ready (Cap.rowSpace (U i)) (Cap.rowSpace (V i))) →
    ∃ (r : Ω → ℕ) (B : ∀ i, Board (Fin (n i)) (r i)),
      BitData src (fun i ↦ boardData (B i)) ∧
      ∀ i, r i ≤ n i ∧ realizes (B i) (Cap.rowSpace (U i)) (Cap.rowSpace (V i))

end GroupOptimization.GeneralDeltaIP.PortChart
