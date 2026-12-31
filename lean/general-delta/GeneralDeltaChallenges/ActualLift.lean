import GeneralDeltaChallenges.ActualGround
import GeneralDeltaChallenges.ForestComplete

/-! # The actual-vertex signed lift, with arbitrary bounded-support relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open StarRepair Subdivision

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def Exact (a z : Fin N → Fin m) (s : Fin p → Fin m)
    (B : Matrix (Fin N) (Fin p) ℤ) :=
  ∀ e i, B e i ≠ 0 ↔ e ∈ star a z (s i)

def touches (a z : Fin N → Fin m) (r : Fin N → ℚ) : Finset (Fin m) :=
  {v | ∃ e ∈ star a z v, r e ≠ 0}

def Convert : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m)) (M : Fin m → Fin N → ℚ),
    Marked a z S M →
    ∃ A : Matrix (Fin N) (Fin m) ℤ, (∀ e, Simple (A e)) ∧
      (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
      readings ℚ A = generated M ∧ distance (readings (ZMod 2) A) (tension (ZMod 2) a z) ≤ S.card

def Restrict : Prop :=
  ∀ {N m p : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m))
    (A : Matrix (Fin N) (Fin m) ℤ),
    (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) →
    (∀ r, thin A r (touches a z r).card) ∧
    ∀ s : Fin p → Fin m, (∀ e, Simple (A.submatrix id s e)) →
      grounded (A.submatrix id s) → Exact a z s (A.submatrix id s)

def defectBound (D k : ℕ) :=
  ForestLift.editBound D k + Nat.log 2 D + (k + 4 * (D * budget D k))

def Lift : Prop :=
  ∀ {N m D k d : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ))
    (R : Set (Fin N → ℚ)), rho L ≤ D →
    distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    (∀ r ∈ R, r ∈ dual L ∧ (touches a z r).card ≤ d) →
    let t := ForestLift.editBound D k
    let q := defectBound D k + d*t
    ∃ (p : ℕ) (s : Fin p → Fin m) (B : Matrix (Fin N) (Fin p) ℤ),
      Injective s ∧ Exact a z s B ∧ Solution L R B (t + q) q

end GroupOptimization.GeneralDeltaIP.Actual
