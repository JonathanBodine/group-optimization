import GeneralDeltaChallenges.Actual

/-! # Keeping a binary column basis among the allowed vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def Retains (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m))
    (s : Fin p → Fin m) :=
  Injective s ∧ (∀ i, s i ∈ S) ∧ grounded (A.submatrix id s) ∧
    finrank (ZMod 2) (readings (ZMod 2) A) ≤ p + (m - S.card) ∧
    ∀ E : Set (Fin N), finrank (ZMod 2) (project (readings (ZMod 2) A) E) ≤
      finrank (ZMod 2) (project (readings (ZMod 2) (A.submatrix id s)) E) + (m - S.card)

def Select : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
    ∀ S : Finset (Fin m), ∃ (p : ℕ) (s : Fin p → Fin m), Retains A S s

end GroupOptimization.GeneralDeltaIP.Actual
