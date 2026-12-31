import GeneralDeltaChallenges.PositivePacking

/-!
# Positive circuits with nonzero value modulo a prime

The marking functional may be chosen after seeing the matrix. A bound
on the packing of circuits with nonzero value forces bounded integer
width, provided the marking row on the gain space stays nonzero modulo p.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

variable {N h r : ℕ}

def Marked (T : Matrix (Fin h) (Fin N) ℤ) (c : Fin N → ℤ) (p : ℕ)
    (x : Fin N → ℤ) : Prop :=
  PositiveCircuit T univ x ∧ ¬ ((p : ℤ) ∣ c ⬝ᵥ x)

/-- A finite-threshold form of 6817c13bc70d56ad.
The zero vector is always a word, and the width test uses ordinary words. -/
def MarkedWidth : Prop :=
  ∀ r d p b : ℕ, p.Prime → d < p → ∃ K : ℝ, 0 < K ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → Wide (sites T W univ 1) K →
      ∀ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) → ¬ Packed (Marked T (a ᵥ* W) p) b

def NullValue (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (c : Fin N → ℤ) (M : ℕ) : Prop :=
  ∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
    (∀ i, (M : ℤ) ∣ (W *ᵥ x) i) → c ⬝ᵥ x = 0

/-- A narrow row on the zero-residue hull gives a nontrivial value that
vanishes on words labelled zero for one fixed larger modulus. -/
def NullDirection : Prop :=
  ∀ Q : ℕ, 0 < Q → ∀ K : ℝ, 0 < K → ∃ M : ℕ, 0 < M ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      ¬ Wide (sites T W univ Q) K → ∀ p : ℕ, p.Prime →
      ∃ a : Fin r → ℤ, (∃ i, ¬ ((p : ℤ) ∣ a i)) ∧ NullValue T W (a ᵥ* W) M

end GroupOptimization.GeneralDeltaIP.Gain
