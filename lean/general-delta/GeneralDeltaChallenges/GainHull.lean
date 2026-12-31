import GeneralDeltaChallenges.LiftInduction
import GeneralDeltaChallenges.Interpolation
import Mathlib.Analysis.Convex.Hull

/-!
# Interior recovery by testing the support function of the residue hull

The finite set consists of the gains of all words on the specified
support with gain zero modulo Q. The two geometric inputs are kept
independent of the arithmetic progressions supplied by splitting.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
  (F : Finset (Fin N))

def WordGain (v : Fin r → ℤ) : Prop :=
  ∃ x : Fin N → ℤ, On F x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ T *ᵥ x = 0 ∧ W *ᵥ x = v

def sites (Q : ℕ) : Set (Fin r → ℝ) :=
  {v | ∃ p : Fin r → ℤ, WordGain T W F ((Q : ℤ) • p) ∧ v = realGain ((Q : ℤ) • p)}

def ClosedGrid (Q : ℕ) : Prop :=
  ∀ p : Fin r → ℤ, realGain ((Q : ℤ) • p) ∈ convexHull ℝ (sites T W F Q) →
    WordGain T W F ((Q : ℤ) • p)

def Wide (S : Set (Fin r → ℝ)) (K : ℝ) : Prop :=
  ∀ a : Fin r → ℤ, a ≠ 0 → ∃ v ∈ S, ∃ w ∈ S, K ≤ realGain a ⬝ᵥ (v - w)

/-- The finite-hull form of lattice flatness. -/
def Flatness : Prop :=
  ∀ r : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → S.Nonempty → Wide S K →
    ∃ z : Fin r → ℤ, realGain z ∈ convexHull ℝ S

def fraction (d : ℕ) : ℝ := 1 / (4 * (d.factorial : ℝ))

/-- Find a multiple of Q with a prescribed residue modulo 2Q+1 in
a contraction of the hull towards any one of its generating points. -/
def Hits (S : Set (Fin r → ℝ)) (Q : ℕ) (η : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v : Fin r → ℤ, ∃ (p z : Fin r → ℤ) (y : Fin r → ℝ),
    (Q : ℤ) • p + ((2 * Q + 1 : ℕ) : ℤ) • z = v ∧ y ∈ convexHull ℝ S ∧
      realGain ((Q : ℤ) • p) = (1 - η) • u + η • y

def FlatHits : Prop :=
  Flatness → ∀ r Q : ℕ, 0 < Q → ∀ η : ℝ, 0 < η →
    ∃ K : ℝ, 0 < K ∧ ∀ S : Set (Fin r → ℝ), S.Finite → Wide S K → Hits S Q η

def InFace (d : ℕ) (y : Fin N → ℝ) : Prop :=
  On F y ∧ (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ y i ∧ y i ≤ 1 / 2) ∧
    realMatrix T *ᵥ y = 0

def RobustWidth : Prop :=
  ∀ r d Q : ℕ, 2 ≤ r → 0 < d → 0 < Q → ∀ K : ℝ, 0 < K →
    ∃ c : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N),
      (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = r) →
      (∃ y, InFace T F d y) → Wide (sites T W F Q) K

def GridInterpolation : Prop :=
  ∀ {N h r B d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    0 < r → 0 < B → 0 < d → Splits T W B → BoundedStack T W d →
    ∀ F : Finset (Fin N), ClosedGrid T W F (modulus r 1 B d)

def InteriorViaWidth : Prop := Flatness → RobustWidth → InteriorRecovery

end GroupOptimization.GeneralDeltaIP.Gain
