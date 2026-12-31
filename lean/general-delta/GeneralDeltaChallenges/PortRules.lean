import GeneralDeltaChallenges.PortMatch
import GeneralDeltaChallenges.SignCode
import GeneralDeltaChallenges.OddProgram

/-! # Recognizing a relative sign with common pivot columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP OddPivot

variable {n r : ℕ}

def tag (X : Set (Fin n)) (i : Fin n) : ZMod 2 := if i ∈ X then 1 else 0

def rules (I : Fin r → Fin n) (A B : Matrix (Fin r) (Fin n) ℚ) : SignTable.labels n :=
  fun a b t ↦ ∀ i, I i = a → B i b = if t = 0 then A i b else -A i b

def Charts : Prop :=
  ∀ {r n : ℕ} (A B : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n),
    valid A I → LinearIndependent ℚ (overQ B).row →
    (∃ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B)) →
    valid B I ∧ ∀ X, Matches X (Cap.rowSpace A) (Cap.rowSpace B) ↔
      SignTable.Admits univ (rules I (chart A I) (chart B I)) (tag X)

def RuleCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {I : ∀ i, Fin (r i) → Fin (n i)}
    {A B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ indices (I i)) →
    SP E (fun i ↦ matrix (A i)) → SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ SignTable.results (rules (I i) (A i) (B i)))

def EquationCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {T U : ∀ i, SignTable.labels (n i)},
    SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ SignTable.results (T i)) → SP E (fun i ↦ SignTable.results (U i)) →
    (∀ i, ∃ X, SignTable.Admits univ (T i) (tag X) ∧ SignTable.Admits univ (U i) (tag X)) →
    ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
      ∀ i, SignTable.Admits univ (T i) (tag (X i)) ∧ SignTable.Admits univ (U i) (tag (X i))

end GroupOptimization.GeneralDeltaIP.PortSign
