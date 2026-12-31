import GeneralDeltaChallenges.CutPrice
import GeneralDeltaIP.FindDisplay.Results

/-! # Compiling uniform comparison finders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

/-- A matrix input has no implicit information about the group. -/
structure Source (P : Encoding) (D : ℕ) where
  n : ℕ
  p : ℕ
  H : Matrix (Fin p) (Fin n) ℤ
  z : Value
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (rowSpace H) ≤ D
  valid : P n (rowSpace H) z

variable {P Q : Encoding} {D : ℕ}

def Source.input (J : Source P D) := matrixRequest J.H J.z

theorem compile (h : Procedure (Source.input (P := P) (D := D))
    (fun J ↦ Q J.n (rowSpace J.H))) : ConvertAt P Q D := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun H z full cap ok ↦ run ⟨_,_,H,z,full,cap,ok⟩⟩

theorem weaken {E F : Encoding} {C D g : ℕ}
    (h : ∀ n X z, rho X ≤ D → E n X z → rho X ≤ C ∧ F n X z)
    (price : BasePricingAt F C g) : BasePricingAt E D g := by
  obtain ⟨q,d,e,run⟩ := price
  refine ⟨q,d,e,fun J hj ↦ run J ?_⟩
  obtain ⟨cap,hf⟩ := h _ _ _ hj.cap hj.display
  exact ⟨hj.full,cap,hj.order,hf⟩

end GroupOptimization.GeneralDeltaIP.Gain.Cut
