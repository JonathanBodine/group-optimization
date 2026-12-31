import GeneralDeltaChallenges.ReadingCap
import GeneralDeltaChallenges.ReadingBuild

/-! # Direct pricing from a grounded incidence matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

variable {N m : ℕ}

def space (A : Matrix (Fin N) (Fin m) ℤ) := Binary.dual (rowSpace Aᵀ)

def ReadSpace : Prop :=
  ∀ {N : ℕ} (B : Chart N), B.R * B.A = 1 → space B.A = rowSpace B.proj

def raw (A : Matrix (Fin N) (Fin m) ℤ) := Value.pair (.idx m) (.integerMatrix A)

def prepare (A : Matrix (Fin N) (Fin m) ℤ) : Chart N := ⟨m,A,(build A m).R⟩

/-- No inverse, tree, packing or component partition is part of the data. -/
def supplied (D : ℕ) : Encoding := fun N X z ↦
  rho X ≤ D ∧ ∃ m : ℕ, ∃ A : Matrix (Fin N) (Fin m) ℤ,
    z = raw A ∧ X = space A ∧ (∀ e, Simple (A e)) ∧ grounded A

def Prepare : Prop :=
  ∀ {N m D : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) → grounded A →
    rho (space A) ≤ D →
      space A = rowSpace (prepare A).proj ∧ (prepare A).Ready (Nat.log 2 D)

def Pure : Prop := ∀ D, Represents (supplied D) (Flow.PureAny (Nat.log 2 D))

def Program : Prop := ∀ D, BasePricing (supplied D) D

def WithWings : Prop :=
  ∀ (E : Encoding) (s D : ℕ), 0 < D → Represents E (Flow.WingFamily s) →
    BasePricing E D → ∀ g k, DisplayPricingAt (productDisplay E (supplied D) D) D g k

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
