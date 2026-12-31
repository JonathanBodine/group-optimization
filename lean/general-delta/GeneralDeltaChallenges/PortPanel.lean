import GeneralDeltaChallenges.PortLift
import GeneralDeltaChallenges.ThreePowers

/-! # Integral input and output matrices between the two label sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}
variable {n N r f h k : ℕ}

structure Panel (n N f : ℕ) where
  M : Matrix (Fin f) (Fin n) ℤ
  X : Matrix (Fin n) (Fin N) ℤ
  Y : Matrix (Fin N) (Fin n) ℤ

def base (D : Boards E p) : Parts E p 0 :=
  fun i ↦ ⟨(D i).T,(D i).a,(D i).b,0,0⟩

def panelMatches [∀ i, Fintype (E i)] (D : Boards E p) (σ : Fin N ≃ Ports I Y)
    (e : Fin n ≃ Labels E Y) (F : Panel n N f) :=
  (∃ ρ : Fin f ≃ Rows p, F.M = (privateMat (base D) Y).submatrix ρ e) ∧
  (∀ z : Fin n → ℚ, z ᵥ* overQ F.X = read ℚ σ (pull ℚ D (read ℚ e.symm z))) ∧
  (∀ z : Fin N → ℚ, z ᵥ* overQ F.Y = read ℚ e (install ℚ D (read ℚ σ.symm z)))

def Panel.back (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) := Aᵀ * F.Y

def Panel.space (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) :=
  Cap.rowSpace F.M ⊔ Cap.rowSpace (F.back A)

def Panel.encode (F : Panel n N f) : Value :=
  .pair (.idx N) (.pair (.integerMatrix F.M) (.pair (.integerMatrix F.X) (.integerMatrix F.Y)))

def Panel.input (F : Panel n N f) (H : Matrix (Fin r) (Fin n) ℤ) : Value :=
  .pair (RecoverRegular.capSource H) F.encode

def Panel.result (F : Panel n N f) (A : Matrix (Fin N) (Fin t) ℤ) : Value :=
  .pair (.integerMatrix Aᵀ) (.pair (.integerMatrix F.M) (.integerMatrix (F.back A)))

def Panel.answer (F : Panel n N f) (h b : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (y : Value) :=
  let U := Cap.rowSpace (H * F.X)
  (¬ RecoverGraph.near (modTwo U) b ∧ y = noResult) ∨
  ∃ (t : ℕ) (A : Matrix (Fin N) (Fin t) ℤ),
    Answer h (RecoverGraph.limit b) U A ∧ y = withResult (F.result A)

def PanelCode : Prop :=
  ∀ h b, ∃ (q : ICode) (d l : ℕ),
    ∀ {n N f r : ℕ} (F : Panel n N f) (H : Matrix (Fin r) (Fin n) ℤ),
      Cap.rho (Cap.rowSpace (H * F.X)) ≤ h →
      Runs q d l (n + N + f + r) (F.input H) (F.answer h b H)

def Forward : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f r : ℕ}
    (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
    panelMatches D σ e F → ∀ (H : Matrix (Fin r) (Fin n) ℤ),
      Cap.rowSpace (H * F.X) = code ℚ D σ (copies (Cap.rowSpace H) e.symm)

def Backward : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}
    (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
    panelMatches D σ e F → ∀ (A : Matrix (Fin N) (Fin t) ℤ),
      F.space A = output D σ e A

end GroupOptimization.GeneralDeltaIP.PortMap
