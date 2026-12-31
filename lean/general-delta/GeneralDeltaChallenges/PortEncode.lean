import GeneralDeltaChallenges.PortMake
import GeneralDeltaChallenges.BitPrograms
import GeneralDeltaChallenges.SignProgram

/-! # Computing integral private blocks on numbered labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode

variable {n r : ℕ}

def orderCols (A : Table (Fin n) r Bin) := A.extended.submatrix id finSumFinEquiv.symm

def signTable (A : Table (Fin n) r Bin) :=
  normalize ((SignTable.signed (orderCols A)).submatrix id finSumFinEquiv)

def integral (A : Table (Fin n) r ℤ) :=
  Value.pair (.integerMatrix A.T) (.pair (.integerVector A.a) (.integerVector A.b))

def boardData (B : Board (Fin n) r) :=
  Value.pair (integral ⟨B.T,B.a,B.b⟩) (.pair (.integerVector B.x) (.integerVector B.y))

def SignTableOK : Prop :=
  ∀ {n r : ℕ} (A : Table (Fin n) r Bin), A.valid → supported A →
    (signTable A).signed ∧ (signTable A).reduce = A

def OrderCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) Bin},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ encoded (A i)) →
    SP E (fun i ↦ matrix (orderCols (A i)))

def NormalizeCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
    {T : ∀ i, Matrix (Fin (r i + 2)) (Fin (n i + 3)) ℤ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (T i)) →
    SP E (fun i ↦ integral (normalize ((T i).submatrix id finSumFinEquiv)))

def SignCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) Bin},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .idx (n i)) → BitData src (fun i ↦ encoded (A i)) →
    BitData src (fun i ↦ integral (signTable (A i)))

def AlterCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) ℤ}
    {X : ∀ i, Set (Fin (n i))}, SP E (fun i ↦ integral (A i)) →
    SP E (fun i ↦ .mask (X i).toFinset) → SP E (fun i ↦ integral ((A i).alter (X i)))

def Readers : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {A : ∀ i, Table (Fin (n i)) (r i) ℤ},
    SP E (fun i ↦ integral (A i)) → (∀ i, (A i).proper) →
    ∃ (x y : ∀ i, Fin (n i) → ℤ),
      SP E (fun i ↦ .integerVector (x i)) ∧ SP E (fun i ↦ .integerVector (y i)) ∧
      ∀ i, Board.Valid (⟨(A i).T,(A i).a,(A i).b,x i,y i⟩ : Board (Fin (n i)) (r i))

end GroupOptimization.GeneralDeltaIP.PortChart
