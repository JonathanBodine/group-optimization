import GeneralDeltaChallenges.PortMatch
import GeneralDeltaChallenges.PortTriangle

/-! # Signing a physical projection and its private subspace together -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def RowPair : Prop :=
  ∀ {ι : Type} [Fintype ι] {Q P Q' P' : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    Cap.rho Q = 1 → Cap.rho P = 1 → Cap.rho Q' = 1 → Cap.rho P' = 1 →
    Saturation.modTwo Q = Saturation.modTwo Q' → Saturation.modTwo P = Saturation.modTwo P' →
    linked (dual Q) → triangle (dual Q) f g → dual P = silent (dual Q) f g → Q' ≤ P' →
    ∃ Z, Matches Z Q Q' ∧ Matches Z P P'

/-- Allow redundant port rows and arbitrary finite physical labels. -/
def LayoutMatch : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ)
    (Q' P' : Submodule ℚ (ι → ℚ)),
    (layout T a b).IsTotallyUnimodular → linked (dual (Cap.rowSpace T)) →
    Cap.rho Q' = 1 → Cap.rho P' = 1 → Q' ≤ P' →
    Binary.rowSpace T = Saturation.modTwo Q' →
    Binary.rowSpace (twin T a b) = Saturation.modTwo P' →
    ∃ Z, Matches Z (Cap.rowSpace T) Q' ∧ Matches Z (Cap.rowSpace (twin T a b)) P'

end GroupOptimization.GeneralDeltaIP.PortSign
