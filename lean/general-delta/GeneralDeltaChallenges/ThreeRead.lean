import GeneralDeltaChallenges.ActualProgram

/-! # A signed lift preserving every additive relation on three labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

variable {N m r p h k q : ℕ}

def respects {E : Type} (U V : Submodule ℚ (E → ℚ)) :=
  ∀ i j k : E, (∀ u ∈ U, u i + u j = u k) → ∀ v ∈ V, v i + v j = v k

def relation (i j k : Fin N) : Fin N → ℚ :=
  Pi.single i 1 + Pi.single j 1 - Pi.single k 1

def tests (U : Submodule ℚ (Fin N → ℚ)) : Set (Fin N → ℚ) :=
  {w | w ∈ dual U ∧ ∃ i j k, w = relation i j k}

def cost (h k : ℕ) := Actual.defectBound h k + 6 * ForestLift.editBound h k

def radius (h k : ℕ) := ForestLift.editBound h k + cost h k

structure Answer (h k : ℕ) (L : Submodule ℚ (Fin N → ℚ))
    (A : Matrix (Fin N) (Fin p) ℤ) : Prop where
  simple : ∀ j, Gain.Reading.Simple (A j)
  root : Gain.Reading.grounded A
  exactAdd : respects L (readings ℚ A)
  near : distance L (readings ℚ A) ≤ radius h k
  cap : rho (readings ℚ A) ≤ 2 ^ cost h k
  packing : Stable.Clause.Packing (Gain.Reading.physical A) (cost h k)

def Small : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
    ∀ w ∈ tests L, w ∈ dual L ∧ (touches a z w).card ≤ 6

def Detect : Prop :=
  ∀ {N : ℕ} (L U : Submodule ℚ (Fin N → ℚ)),
    respects L U ↔ ∀ w ∈ tests L, w ∈ dual U

def Obtain : Prop :=
  ∀ {N m h k : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
    rho L ≤ h → distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∃ (p : ℕ) (A : Matrix (Fin N) (Fin p) ℤ), Answer h k L A

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP

def Compile : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r N : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ},
    SP E (fun i ↦ .idx (N i)) → SP E (fun i ↦ .integerMatrix (H i)) →
    ∃ (b : Ω → ℕ) (B : ∀ i, Fin (b i) → Fractions (N i)),
      (∀ i, b i ≤ N i ^ 3) ∧ SP E (fun i ↦ listData (B i)) ∧
        ∀ i, tests (Cap.rowSpace (H i)) ⊆ listed (B i) ∧ listed (B i) ⊆ insert 0 (tests (Cap.rowSpace (H i)))

def result (h k : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (v : Value) :=
  ∃ (p : ℕ) (A : Matrix (Fin N) (Fin p) ℤ), v = .integerMatrix Aᵀ ∧ Answer h k (Cap.rowSpace H) A

def Compute : Prop :=
  ∀ h k, ∃ (q : ICode) (d e : ℕ),
    ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
      LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
      distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
      Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H)

end GroupOptimization.GeneralDeltaIP.ThreeRead
