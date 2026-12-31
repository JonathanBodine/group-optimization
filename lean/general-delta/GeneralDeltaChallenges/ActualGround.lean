import GeneralDeltaChallenges.ActualSelect

/-! # Defect, cap and exact relations after selecting actual vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

def CompareRanks : Prop :=
  ∀ {N m D k t : ℕ} (L : Submodule ℚ (Fin N → ℚ)) (A : Matrix (Fin N) (Fin m) ℤ),
    rho L ≤ D → distance L (readings ℚ A) ≤ t →
    distance (modTwo L) (readings (ZMod 2) A) ≤ k → Defect A (t + Nat.log 2 D + k)

def SignedCap : Prop :=
  ∀ {N m k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
    grounded A → Defect A k → rho (readings ℚ A) ≤ 2 ^ k

def Preserve : Prop :=
  ∀ {N m p k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (S : Finset (Fin m)) (s : Fin p → Fin m),
    (∀ e, Simple (A e)) → Retains A S s → Defect A k →
      Defect (A.submatrix id s) (k + (m - S.card)) ∧
      distance (readings ℚ A) (readings ℚ (A.submatrix id s)) ≤ k + (m - S.card)

structure Solution (L : Submodule ℚ (Fin N → ℚ)) (R : Set (Fin N → ℚ))
    (A : Matrix (Fin N) (Fin m) ℤ) (b q : ℕ) : Prop where
  simple : ∀ e, Simple (A e)
  root : grounded A
  exactRelations : ∀ r ∈ R, r ∈ dual (readings ℚ A)
  near : distance L (readings ℚ A) ≤ b
  cap : rho (readings ℚ A) ≤ 2 ^ q
  packing : Stable.Clause.Packing (physical A) q

def Repair : Prop :=
  ∀ {N m t d k : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Submodule ℚ (Fin N → ℚ))
    (R : Set (Fin N → ℚ)), (∀ e, Simple (A e)) →
    distance L (readings ℚ A) ≤ t → Defect A k →
    (∀ r ∈ R, r ∈ dual L ∧ thin A r d) →
    ∃ (p : ℕ) (s : Fin p → Fin m), Injective s ∧
      Solution L R (A.submatrix id s) (t + (k + d*t)) (k + d*t)

end GroupOptimization.GeneralDeltaIP.Actual
