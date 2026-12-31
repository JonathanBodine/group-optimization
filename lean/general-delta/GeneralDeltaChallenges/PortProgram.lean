import GeneralDeltaChallenges.PortLocate

/-! # Computing a common physical signing on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n r u v : ℕ}

def request (T : Matrix (Fin r) (Fin n) ℤ) (a b : Fin n → ℤ)
    (Q : Matrix (Fin u) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.integerMatrix T)
    (.pair (.integerVector a) (.pair (.integerVector b)
      (.pair (.integerMatrix Q) (.integerMatrix P))))))

def Program : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n r u v : ℕ} (T : Matrix (Fin r) (Fin n) ℤ)
    (a b : Fin n → ℤ) (Q : Matrix (Fin u) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ),
    (layout T a b).IsTotallyUnimodular → linked (dual (Cap.rowSpace T)) →
    Cap.rho (Cap.rowSpace Q) = 1 → Cap.rho (Cap.rowSpace P) = 1 →
    Cap.rowSpace Q ≤ Cap.rowSpace P →
    Binary.rowSpace T = Saturation.modTwo (Cap.rowSpace Q) →
    Binary.rowSpace (twin T a b) = Saturation.modTwo (Cap.rowSpace P) →
    Runs q d e (n + r + u + v) (request T a b Q P) (fun y ↦
      ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧
        Matches X (Cap.rowSpace (twin T a b)) (Cap.rowSpace P) ∧ y = .mask X.toFinset)

end GroupOptimization.GeneralDeltaIP.PortSign
