import GeneralDeltaChallenges.WordParts

/-! # Lemma 7.2, the longest-partition test for any integer lattice

We use integral submodules so that no saturation is assumed. Coordinates
of every summand have the weak sign of the total. In particular, all
parts vanish wherever the total is zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset

variable {N m r : ℕ}

def Agrees (x y : Fin N → ℤ) : Prop :=
  ∀ j, (0 ≤ x j → 0 ≤ y j) ∧ (x j ≤ 0 → y j ≤ 0)

def Conformal (x y : Fin N → ℤ) : Prop :=
  ∀ j, min 0 (x j) ≤ y j ∧ y j ≤ max 0 (x j)

structure Parts (Y : Submodule ℤ (Fin N → ℤ)) (x : Fin N → ℤ)
    (f : Fin m → Fin N → ℤ) : Prop where
  mem : ∀ i, f i ∈ Y
  nz : ∀ i, f i ≠ 0
  signs : ∀ i, Agrees x (f i)
  total : ∑ i, f i = x

structure Longest (Y : Submodule ℤ (Fin N → ℤ)) (x : Fin N → ℤ)
    (f : Fin m → Fin N → ℤ) : Prop extends Parts Y x f where
  maximal : ∀ {k : ℕ} (g : Fin k → Fin N → ℤ), Parts Y x g → k ≤ m

/-- For a conformal family these are precisely the coordinate intervals
between minus the negative-sign sum and the positive-sign sum. -/
def SignedBox (f : Fin m → Fin N → ℤ) (A : Finset (Fin m))
    (s : Fin m → ℤ) (y : Fin N → ℤ) : Prop :=
  ∀ j, (∑ i ∈ A, min 0 (s i * f i j)) ≤ y j ∧ y j ≤ ∑ i ∈ A, max 0 (s i * f i j)

def ratGain (p : Fin r → ℤ) : Fin r → ℚ := fun i => (p i : ℚ)

variable (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ)

/-- Rounding is required only on subsets with rationally independent
gains and for nonnegative rational weights of small total mass. -/
def LongestTest (ε : ℝ) (L : ℕ) : Prop :=
  ∀ (x : Fin N → ℤ), x ∈ Y → ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Longest Y x f →
    ∀ (A : Finset (Fin m)) (s : Fin m → ℤ) (u : Fin m → ℚ) (p : Fin r → ℤ),
      LinearIndependent ℚ (fun i : A => ratGain (W *ᵥ f i.val)) →
      (∀ i ∈ A, |s i| = 1) → (∀ i ∈ A, 0 ≤ u i) → ((∑ i ∈ A, u i : ℚ) : ℝ) ≤ ε →
      (∑ i ∈ A, (u i * (s i : ℚ)) • ratGain (W *ᵥ f i)) = (L : ℚ) • ratGain p →
      ∃ z ∈ Y, W *ᵥ z = (L : ℤ) • p ∧ SignedBox f A s z

/-- Part 1, with a specified primitive direction and positive multiplier. -/
def LatticeSplits (B : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ p q : Fin r → ℤ, ∀ n : ℕ, 0 < n → q ⬝ᵥ p = 1 → W *ᵥ x = (n : ℤ) • p →
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Parts Y x f ∧
      ∀ i, ∃ j : ℕ, 0 < j ∧ j ≤ B ∧ W *ᵥ f i = (j : ℤ) • p

/-- A Graver element of the zero-gain sublattice of Y. -/
def ZeroGraver (x : Fin N → ℤ) : Prop :=
  x ∈ Y ∧ W *ᵥ x = 0 ∧ x ≠ 0 ∧
    ∀ y ∈ Y, W *ᵥ y = 0 → Conformal x y → y = 0 ∨ y = x

/-- Part 2 bounds every conformal partition in the larger lattice. -/
def GraverLength (B : ℕ) : Prop :=
  ∀ (x : Fin N → ℤ), ZeroGraver Y W x →
    ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Parts Y x f → m ≤ (2 * B * B.factorial)^r

def LongestSplitting : Prop :=
  ∀ (r L : ℕ) (ε : ℝ), 0 < r → 0 < L → 0 < ε → ε ≤ 1 →
    ∃ B : ℕ, 0 < B ∧ ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ))
      (W : Matrix (Fin r) (Fin N) ℤ), LongestTest Y W ε L →
      LatticeSplits Y W B ∧ GraverLength Y W B

end GroupOptimization.GeneralDeltaIP.Paper.S7
