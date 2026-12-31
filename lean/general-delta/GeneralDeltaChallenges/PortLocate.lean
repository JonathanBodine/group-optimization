import GeneralDeltaChallenges.PortRules
import GeneralDeltaChallenges.PortRows

/-! # Solving both sets of relative-sign constraints on integral row generators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def MakeRules : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r s n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
    (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i))) →
    ∃ T : ∀ i, SignTable.labels (n i), SP E (fun i ↦ SignTable.results (T i)) ∧
      ∀ i X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ↔
        SignTable.Admits univ (T i) (tag X)

def Locate : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r s u v n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    {C : ∀ i, Matrix (Fin (u i)) (Fin (n i)) ℤ}
    {D : ∀ i, Matrix (Fin (v i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ .integerMatrix (A i)) → SP E (fun i ↦ .integerMatrix (B i)) →
    SP E (fun i ↦ .integerMatrix (C i)) → SP E (fun i ↦ .integerMatrix (D i)) →
    (∀ i, ∃ X, Matches X (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
      Matches X (Cap.rowSpace (C i)) (Cap.rowSpace (D i))) →
    ∃ X : ∀ i, Set (Fin (n i)), SP E (fun i ↦ .mask (X i).toFinset) ∧
      ∀ i, Matches (X i) (Cap.rowSpace (A i)) (Cap.rowSpace (B i)) ∧
        Matches (X i) (Cap.rowSpace (C i)) (Cap.rowSpace (D i))

end GroupOptimization.GeneralDeltaIP.PortSign
