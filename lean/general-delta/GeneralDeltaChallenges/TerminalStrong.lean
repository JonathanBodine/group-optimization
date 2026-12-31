import GeneralDeltaChallenges.ShoreShift

/-! # Shortening arbitrary generators before a comparison search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def Shorten : Prop :=
  ∀ D {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ RecoverRegular.capSource (H i)) →
    (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
    ∃ (s : Ω → ℕ) (M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ RecoverRegular.capSource (M i)) ∧
      ∀ i, s i ≤ n i ∧ LinearIndependent ℚ (overQ (M i)).row ∧
        (∀ j k, |M i j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace (M i) = Cap.rowSpace (H i)

def Strong (D a : ℕ) (P : Gain.Encoding) :=
  ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
    Cap.rho (Cap.rowSpace H) ≤ D → d₂ (Cap.rowSpace H) ≤ a →
    Runs q d e (r+n) (RecoverRegular.capSource H) (P n (Cap.rowSpace H))

def StrongOfBits : Prop :=
  ∀ D a (P : Gain.Encoding), Gain.ConvertAt (Gain.closeDisplay a) P D → Strong D a P

end GroupOptimization.GeneralDeltaIP.Terminals
