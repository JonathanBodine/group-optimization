import GeneralDeltaChallenges.ActualLift

/-! # Computing the grounded selection on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {N m p t d b : ℕ} {A : Matrix (Fin N) (Fin m) ℤ}
    {L : Submodule ℚ (Fin N → ℚ)} {B : Matrix (Fin b) (Fin N) ℤ}

def slots (S : Finset (Fin m)) : Fin S.card → Fin m := S.orderEmbOfFin rfl

def restrictTo (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m)) :=
  A.submatrix id (slots S)

def ChosenKeeps : Prop :=
  ∀ {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m))
    (s : Fin p → Fin S.card), (∀ e, Simple (A e)) → Core.Chosen (restrictTo A S) s →
    Retains A S (slots S ∘ s)

def relations (B : Matrix (Fin b) (Fin N) ℤ) := Set.range (overQ B).row

def request (A : Matrix (Fin N) (Fin m) ℤ) (B : Matrix (Fin b) (Fin N) ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (raw A) (.integerMatrix B))

def answer (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ) : Value :=
  .pair (Path.labels s) (raw Y)

def reply (A : Matrix (Fin N) (Fin m) ℤ) (B : Matrix (Fin b) (Fin N) ℤ) (out : Value) :=
  ∃ (p : ℕ) (s : Fin p → Fin m), Retains A (keep A (relations B)) s ∧
    out = answer s (A.submatrix id s)

def RepairCode : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {N m b : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)
    (B : Matrix (Fin b) (Fin N) ℤ), (∀ i, Simple (A i)) →
    Runs q d e (N + m + b) (request A B) (reply A B)

def SelectionSound : Prop :=
  ∀ {N m t d k p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
    (R : Set (Fin N → ℚ)), (∀ e, Simple (A e)) →
    distance L (readings ℚ A) ≤ t → Defect A k →
    (∀ r ∈ R, r ∈ dual L ∧ thin A r d) →
    ∀ s : Fin p → Fin m, Retains A (keep A R) s →
      Solution L R (A.submatrix id s) (t + (k + d*t)) (k + d*t)

end GroupOptimization.GeneralDeltaIP.Actual
