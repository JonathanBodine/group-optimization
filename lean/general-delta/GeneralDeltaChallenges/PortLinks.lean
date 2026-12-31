import GeneralDeltaChallenges.Readings

/-! # Signed exports on three sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortLinks

open Finset Matrix Module Function
open GroupOptimization.GeneralDeltaIP.Flow Gain.Reading
open scoped Classical

variable {t N : ℕ} {A : Matrix (Fin N) (Fin t) ℤ}

def links (A : Matrix (Fin N) (Fin t) ℤ) : Set (Dart (Fin t)) :=
  {e | ∃ r, Gain.Reading.row A r = e.val}

def place (S : Finset (Fin t)) (η z : Fin t → ℤ) :=
  OnSites S z ∧ (mass z = 2 → η ⬝ᵥ z = 0)

def Presents (A : Matrix (Fin N) (Fin t) ℤ) (z : Fin t → ℤ) :=
  z = 0 ∨ ∃ e, Gain.Reading.row A e = z

def AllowedRows : Prop :=
  ∀ {N t : ℕ} (A : Matrix (Fin N) (Fin t) ℤ), (∀ i, Simple (A i)) →
    ∀ z, Presents A z → Allowed (links A) z

def Packing : Prop :=
  ∀ {N t q : ℕ} (A : Matrix (Fin N) (Fin t) ℤ),
    Stable.Clause.Packing (physical A) q → (lift (links A)).Pack univ q

def Ternary : Prop :=
  ∀ {t : ℕ} {x : Fin t → ℤ}, Simple x → mass x ≤ 2 ∧ ∀ i, |x i| ≤ 1

def Polarize : Prop :=
  ∀ {t : ℕ} (x y : Fin t → ℤ), Simple x → Simple y → Simple (x+y) →
    ∃ (S : Finset (Fin t)) (η : Fin t → ℤ),
      S.card ≤ 3 ∧ Signs η ∧ place S η x ∧ place S η y ∧ place S η (x+y)

end GroupOptimization.GeneralDeltaIP.PortLinks
