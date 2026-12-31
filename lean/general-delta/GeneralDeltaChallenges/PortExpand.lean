import GeneralDeltaChallenges.PortCoefficients
import GeneralDeltaChallenges.PortWings
import GeneralDeltaChallenges.Actual
import GeneralDeltaChallenges.Replication

/-! # Expanding a matrix on the ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

def parts (D : Boards E p) (A : Matrix (Fin t) (Ports I Y) ℚ) : Parts E p t :=
  fun i ↦ ⟨(D i).T,(D i).a,(D i).b,A.col (.inl (i,0)),A.col (.inl (i,1))⟩

def plain (A : Matrix (Fin t) (Ports I Y) ℚ) := A.submatrix id Sum.inr

def Assemble : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {t : ℕ}, (∀ i, (D i).Valid) →
    ∀ A : Matrix (Fin t) (Ports I Y) ℚ, allowed ℚ D (Display.space A) →
      (∀ i, (parts D A i).Good) ∧ compact (parts D A) (plain A) = A

def Expand : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {t : ℕ} (A : Matrix (Fin t) (Ports I Y) ℚ),
    Display.space (expanded (parts D A) (plain A)) = rebuild ℚ D (Display.space A)

def Preserve : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
    ∀ U : Submodule ℚ (Ports I Y → ℚ), allowed ℚ D U →
      Cap.spectrum (rebuild ℚ D U) = Cap.spectrum U ∧ Cap.rho (rebuild ℚ D U) = Cap.rho U

def Compress : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}, (∀ i, (D i).Valid) →
    ∀ L : Submodule ℚ (Labels E Y → ℚ), fits ℚ D L →
      Cap.spectrum (coefficients ℚ D L) = Cap.spectrum L ∧ Cap.rho (coefficients ℚ D L) = Cap.rho L

def Signed : Prop :=
  ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p} {n N q t : ℕ}, (∀ i, (D i).Valid) →
    ∀ (A : Matrix (Fin N) (Fin t) ℤ) (σ : Ports I Y → Fin N) (e : Fin n ≃ Labels E Y),
    allowed ℚ D (Replication.copies (Actual.readings ℚ A) σ) →
    (∀ j, Gain.Reading.Simple (A j)) → Stable.Clause.Packing (Gain.Reading.physical A) q →
    Flow.WingFamily q n (Replication.copies (rebuild ℚ D
      (Replication.copies (Actual.readings ℚ A) σ)) e)

end GroupOptimization.GeneralDeltaIP.PortMap
