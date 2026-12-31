import GeneralDeltaChallenges.Wings

/-! # Detecting charged blocks with a single private word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {N h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ}

def Wings.value (D : Wings I M P) (b : I) (x : Fin N → ℤ) : Fin r → ℤ :=
  P *ᵥ portion D.owner b x

def Wings.cost [Fintype I] (D : Wings I M P) (x : Fin N → ℤ) (η : I → Fin r → ℤ) : ℤ :=
  ∑ b, |η b ⬝ᵥ D.value b x|

def WitnessWord : Prop :=
  ∀ {N h r : ℕ} {I : Type} [Fintype I] (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P), M *ᵥ (1 : Fin N → ℤ) = 0 →
    ∃ x, Word M x ∧ ∀ b η, Signs η → D.value b 1 ≠ 0 →
      D.polarity b ⬝ᵥ D.value b x = 0 → η ⬝ᵥ D.value b 1 = 0 →
      η ⬝ᵥ D.value b x = 0 → ∀ y, Word M y → η ⬝ᵥ D.value b y = 0

def PartPrice : Prop :=
  ∀ {N h r c : ℕ} {I : Type} [Fintype I] (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P), M *ᵥ (1 : Fin N → ℤ) = 0 →
    P *ᵥ (1 : Fin N → ℤ) = 0 → JointLimit M P c →
    ∀ η, Signs η → ∀ b x, Word M x → |η ⬝ᵥ D.value b x| ≤ 18 * (c : ℤ)

def Budget : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∀ x, Word M x →
    ∃ η : Fin r → ℤ, Signs η ∧
      D.cost x D.polarity + D.cost x (fun _ ↦ η) + D.cost 1 (fun _ ↦ η) ≤ (k : ℤ)

def BudgetReduction : Prop := SwitchPieces → Budget

end GroupOptimization.GeneralDeltaIP.Flow
