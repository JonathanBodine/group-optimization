import GeneralDeltaChallenges.OddSteps

/-! # Computing the successive pivot lists at fixed cap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def indices (I : Fin r → Fin n) := Value.vec r fun i ↦ .idx (I i).val

def matrix (A : Matrix (Fin r) (Fin n) ℚ) := Value.vec r fun i ↦ .rats (A i)

def LookUp : Prop :=
  ∀ {Ω : Type} {E : Env Ω} (S : Finset ℚ) {x : Ω → ℚ}, SP E (fun i ↦ .rat (x i)) →
    (∀ i, x i ∈ S) → ∀ f : ℚ → ℚ, SP E (fun i ↦ .rat (f (x i)))

def AdvanceCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} (D : ℕ),
    SP E (fun i ↦ indices (I i)) → SP E (fun i ↦ matrix (A i)) →
    (∀ i j k, A i j k ∈ values D) → SP E (fun i ↦ indices (advance (A i) (I i)))

def SearchCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} (D t : ℕ),
    SP E (fun i ↦ indices (I i)) → SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ .integerMatrix (H i)) →
    (∀ i, valid (H i) (I i)) → (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    SP E (fun i ↦ indices (search (H i) (I i) t))

end GroupOptimization.GeneralDeltaIP.OddPivot
