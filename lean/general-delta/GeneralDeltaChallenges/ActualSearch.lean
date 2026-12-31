import GeneralDeltaChallenges.ActualCode
import GeneralDeltaChallenges.ForestStitch

/-! # Finding a signed matrix before relation repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

def Realize : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (S : Finset (Fin m)) (M : Fin m → Fin N → ℚ),
    Marked a z S M →
    ∃ A : Matrix (Fin N) (Fin m) ℤ, (∀ e, Simple (A e)) ∧
      (∀ e i, A e i ≠ 0 ↔ i ∉ S ∧ e ∈ star a z i) ∧
      readings ℚ A = generated M ∧ distance (readings (ZMod 2) A) (tension (ZMod 2) a z) ≤ S.card ∧
      (overQ A).col = M

structure Preliminary (D k : ℕ) (L : Submodule ℚ (Fin N → ℚ))
    (a z : Fin N → Fin m) (A : Matrix (Fin N) (Fin m) ℤ) : Prop where
  simple : ∀ e, Simple (A e)
  near : distance L (readings ℚ A) ≤ ForestLift.editBound D k
  gap : Defect A (defectBound D k)
  shape : ∃ S : Finset (Fin m), ∀ e v, A e v ≠ 0 ↔ v ∉ S ∧ e ∈ star a z v

def FindSigned : Prop :=
  ∀ (D k : ℕ) {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ} [∀ i, Nonempty (Fin (m i))]
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)},
    SP E (fun i ↦ StarCode.pack (H i) (a i) (z i)) →
    (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    (∀ i, distance (modTwo (Cap.rowSpace (H i))) (tension (ZMod 2) (a i) (z i)) ≤ k) →
    ∃ A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ,
      SP E (fun i ↦ raw (A i)) ∧ ∀ i, Preliminary D k (Cap.rowSpace (H i)) (a i) (z i) (A i)

end GroupOptimization.GeneralDeltaIP.Actual
