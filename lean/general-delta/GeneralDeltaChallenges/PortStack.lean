import GeneralDeltaChallenges.PortPanel

/-! # Rank, packing and primitive minors of the computed matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N r f h k q : ℕ}

/-- The returned public and private rows are independent together.
The link set uses the same signed readings as the packed graph. -/
def Stack (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) :=
  LinearIndependent ℚ ((overQ (F.back A)).fromRows (overQ F.M)).row ∧
  ∃ (J : Type) (_ : Fintype J) (B : Flow.Wings J F.M (F.back A)), B.links = PortLinks.links A

def Solid : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}, (∀ i, (D i).Valid) →
    ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
    (A : Matrix (Fin N) (Fin t) ℤ), panelMatches D σ e F →
      allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) → (∀ i, Gain.Reading.Simple (A i)) →
      Gain.Reading.grounded A → Stack F A

def Success (F : Panel n N f) (h k : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (y : Value) :=
  ∃ (t : ℕ) (A : Matrix (Fin N) (Fin t) ℤ), y = withResult (F.result A) ∧
    Answer h k (Cap.rowSpace (H * F.X)) A ∧ Stack F A ∧ dyadic (F.space A) ∧
    WingNear h k n (Cap.rowSpace H) (F.space A)

def Conclude : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f r h b : ℕ}, (∀ i, (D i).Valid) →
    ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
    (H : Matrix (Fin r) (Fin n) ℤ), panelMatches D σ e F →
    fits ℚ D (copies (Cap.rowSpace H) e.symm) →
    ∀ y, F.answer h b H y → y = noResult ∨ Success F h (RecoverGraph.limit b) H y

def PanelProgram : Prop :=
  ∀ h k, ∃ (q : ICode) (d l : ℕ),
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f r : ℕ}, (∀ i, (D i).Valid) →
    ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
    (H : Matrix (Fin r) (Fin n) ℤ), panelMatches D σ e F →
    fits ℚ D (copies (Cap.rowSpace H) e.symm) → Cap.rho (Cap.rowSpace H) ≤ h →
    ∀ W, distance (modTwo (copies (Cap.rowSpace H) e.symm)) W ≤ k → compatible D W →
    Runs q d l (n + N + f + r) (F.input H) (Success F h (RecoverGraph.limit (2*k)) H)

end GroupOptimization.GeneralDeltaIP.PortMap
