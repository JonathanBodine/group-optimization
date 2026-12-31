import GeneralDeltaChallenges.OddCode

/-! # Computing a rational and a binary basis on the same columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def input (H : Matrix (Fin r) (Fin n) ℤ) :=
  Value.pair (.idx n) (.integerMatrix H)

def result (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  let A := chart H I
  Value.pair (indices I) (.pair (matrix A) (.integerMatrix (reduce A)))

structure Certified (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) : Prop where
  validPivot : valid H I
  oddMinor : ¬ 2 ∣ normalized H I
  oddDen : ready (chart H I)
  identity : (chart H I).submatrix id I = 1
  binaryIdentity : (reduce (chart H I)).submatrix id I = 1
  span : Binary.rowSpace (reduce (chart H I)) = modTwo (Cap.rowSpace H)
  full : LinearIndependent (ZMod 2) ((reduce (chart H I)).map (Int.castRingHom (ZMod 2))).row

def correct (H : Matrix (Fin r) (Fin n) ℤ) (z : Value) :=
  ∃ I, Certified H I ∧ z = result H I

def Compute : Prop :=
  ∀ (D : ℕ) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}, SP E (fun i ↦ input (H i)) →
    (∀ i, LinearIndependent ℚ (overQ (H i)).row) →
    (∀ i, rho (Cap.rowSpace (H i)) ≤ D) →
    ∃ I : ∀ i, Fin (r i) → Fin (n i),
      SP E (fun i ↦ result (H i) (I i)) ∧ ∀ i, Certified (H i) (I i)

def Program : Prop :=
  ∀ D : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
      LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ D →
      Runs q d e (r + n) (input H) (correct H)

end GroupOptimization.GeneralDeltaIP.OddPivot
