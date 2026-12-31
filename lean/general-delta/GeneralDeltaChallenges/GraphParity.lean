import GeneralDeltaChallenges.GraphNearby

/-! # Comparison from the parity of the original inequality rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {N m n p r D k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {I : Instance}

def residue (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun e j ↦ A e j % 2

def oddExceptions (A : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin m) :=
  {e | 2 < #{j | Odd (A e j)}}

def sparsify (A : Matrix (Fin m) (Fin n) ℤ) := Core.clean (residue A)

def OddRows : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    Core.exceptions (residue A) = oddExceptions A

def ModDistance : Prop :=
  ∀ {D : ℕ} (I : Instance), I.Promised D →
    distance (modTwo (readings ℚ I.A)) (readings (ZMod 2) (residue I.A)) ≤ Nat.log 2 D

def OddDistance : Prop :=
  ∀ {D : ℕ} (I : Instance), I.Promised D →
    close I (head (sparsify I.A)) (tail (sparsify I.A)) (Nat.log 2 D + (oddExceptions I.A).card)

def OddIP : Prop :=
  ∀ D k, 0 < D → SolvesOn fun I ↦ I.Promised D ∧ (oddExceptions I.A).card ≤ k

end GroupOptimization.GeneralDeltaIP.GraphGuide
