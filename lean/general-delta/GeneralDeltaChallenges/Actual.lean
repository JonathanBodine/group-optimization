import GeneralDeltaChallenges.SignedCore
import GeneralDeltaChallenges.Regularity

/-! # Signed incidence readings on actual graph vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

/-- A nonsingular signed incidence subsystem. The loss in binary rank
counts the factors of two without extracting a cycle decomposition. -/
def SquareBound : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), (∀ e, Simple (A e)) →
    A.det.natAbs ≤ 2 ^ (m - (A.map (Int.castRingHom (ZMod 2))).rank)

def readings (K : Type) [Field K] (A : Matrix (Fin N) (Fin m) ℤ) :=
  Submodule.span K (Set.range (A.map (Int.castRingHom K)).col)

def Defect (A : Matrix (Fin N) (Fin m) ℤ) (k : ℕ) :=
  ∀ S : Set (Fin N), finrank ℚ (project (readings ℚ A) S) ≤
    finrank (ZMod 2) (project (readings (ZMod 2) A) S) + k

/-- Original relations may have arbitrary rational coefficients.
Only the number of vertices on which they are visible is bounded. -/
def thin (A : Matrix (Fin N) (Fin m) ℤ) (r : Fin N → ℚ) (d : ℕ) :=
  #{v | (A.map (Int.castRingHom ℚ)).col v ⬝ᵥ r ≠ 0} ≤ d

def keep (A : Matrix (Fin N) (Fin m) ℤ) (R : Set (Fin N → ℚ)) : Finset (Fin m) :=
  {v | ∀ r ∈ R, (A.map (Int.castRingHom ℚ)).col v ⬝ᵥ r = 0}

def Violations : Prop :=
  ∀ {N m t d : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
    (R : Set (Fin N → ℚ)), distance L (readings ℚ A) ≤ t →
    (∀ r ∈ R, r ∈ dual L ∧ thin A r d) → m ≤ (keep A R).card + d * t

end GroupOptimization.GeneralDeltaIP.Actual
