import GeneralDeltaChallenges.ThreeRead
import GeneralDeltaChallenges.RegularFromCap

/-! # A signed approximation without an input graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {r N : ℕ}

def answer (h b : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (y : Value) :=
  (¬ RecoverGraph.near (modTwo (Cap.rowSpace H)) b ∧ y = noResult) ∨
  ∃ v, result h (RecoverGraph.limit b) H v ∧ y = withResult v

def Auto : Prop :=
  ∀ h b, ∃ (q : ICode) (d e : ℕ),
    ∀ {r N : ℕ} (H : Matrix (Fin r) (Fin N) ℤ), rho (Cap.rowSpace H) ≤ h →
      Runs q d e (r+N) (RecoverRegular.capSource H) (answer h b H)

end GroupOptimization.GeneralDeltaIP.ThreeRead
