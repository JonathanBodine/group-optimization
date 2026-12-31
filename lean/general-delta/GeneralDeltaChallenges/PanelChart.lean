import GeneralDeltaChallenges.ShoreAttempt
import GeneralDeltaChallenges.Complement

/-! # Integral height coordinates for a supplied panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix PortMap Shore Replication GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n f t : ℕ}

def OrientedPanel (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  (∃ (S : Shore.Family n) (p : Fin n → ℕ) (D : Boards (Domain S) p) (e : Fin n ≃ Cells S),
    (∀ i, (D i).Valid) ∧ panelMatches D (ports n) e F ∧
    allowed ℚ D (copies (Actual.readings ℚ A) (ports n).symm)) ∧
  (∀ j, Gain.Reading.Simple (A j)) ∧ Gain.Reading.grounded A ∧ Stack F A

def panelChart (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ)
    (R : Matrix (Fin (t+f)) (Fin n) ℤ) : Gain.Reading.Chart n :=
  ⟨t+f, (Gain.stack (F.back A) F.M)ᵀ, R⟩

def heightLimit (n : ℕ) : ℕ := n * 3 * (n * (n * 2))

structure PanelInverse (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ)
    (R : Matrix (Fin (t+f)) (Fin n) ℤ) : Prop where
  left : R * (Gain.stack (F.back A) F.M)ᵀ = 1
  small : ∀ i : Fin t, ∀ j, |R (i.castAdd f) j| ≤ (heightLimit n : ℤ)
  space : Cap.rowSpace (panelChart F A R).proj = Binary.dual (F.space A)

def PanelChartCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n t f : Ω → ℕ}
    {F : ∀ i, PortMap.Panel (n i) (n i*3) (f i)}
    {A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ},
    SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ (F i).encode) → SP E (fun i ↦ (F i).result (A i)) →
    (∀ i, OrientedPanel (F i) (A i)) →
    ∃ R : ∀ i, Matrix (Fin (t i + f i)) (Fin (n i)) ℤ,
      SP E (fun i ↦ (panelChart (F i) (A i) (R i)).input) ∧
      ∀ i, PanelInverse (F i) (A i) (R i)

end GroupOptimization.GeneralDeltaIP.Terminals
