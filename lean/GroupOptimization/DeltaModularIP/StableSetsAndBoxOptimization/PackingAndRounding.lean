module

public import Challenges.DeltaModularIP.Shared.StableSets
public import Challenges.DeltaModularIP.Shared.Slices
public import Challenges.DeltaModularIP.Shared.RootInequalities

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-- Equations (15.1) and (15.2). List the edges and odd cycles with coefficients.
Repeated sets can be combined by summing their coefficients. -/
structure Packing (H : SimpleGraph (Fin n)) (K : Type) where
  size : ℕ
  piece : Fin size → Piece H
  coeff : Fin size → K

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

/-- Equation (15.2). The nonnegative coefficients give total charge wᵢ at each vertex. -/
def Packing.Feasible [LE K] (P : Packing H K) (w : Fin n → ℤ) : Prop :=
  (∀ j, 0 ≤ P.coeff j) ∧
    ∀ i, (∑ j, if i ∈ Set.range (P.piece j).vertex then P.coeff j else 0) = (w i : K)

/-- Equations (15.1) and (15.2). Only the odd cycles contribute to the objective. -/
def Packing.total (P : Packing H K) : K :=
  ∑ j, if Odd (P.piece j).length then P.coeff j else 0

/-- Equation (15.2). The value θ of the packing linear program. -/
def θ (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) : ℝ :=
  sSup {a | ∃ P : Packing H ℝ, P.Feasible w ∧ P.total = a}

/-- Theorem 15.2. A sparse rational packing attaining θ and certifying the gap (15.1). -/
def Certificate (q : ℕ) (w : Fin n → ℤ) (S : Finset (Fin n)) (P : Packing H ℚ) : Prop :=
  P.Feasible w ∧ P.size ≤ n ∧ (P.total : ℝ) = θ H w ∧
    (∑ i, (w i : ℚ)) - 2 * weight w S ≤ 16 * q * P.total

/-- Section 17. A word is a nonzero binary vector of the kernel. -/
def Word (T : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  Binary x ∧ T *ᵥ x = 0 ∧ x ≠ 0

/-- Section 17. For T totally unimodular represent a positive circuit by its
indicator. Minimality compares its support with all nonnegative real kernel vectors. -/
def PositiveCircuit (T : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Prop :=
  Word T x ∧ ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 →
    realMat T *ᵥ y = 0 → (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

/-- Lemma 17.5 and Section 17.4. The level polytope 𝒦 of the real kernel in the unit box. -/
def levelPolytope (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) :
    Set (Fin k → ℝ) :=
  (realMat F).mulVec '' {x | realMat T *ᵥ x = 0 ∧ 0 ≤ x ∧ x ≤ 1}

/-- Sections 17.4–17.5. Independence of the stacked rows means T has full row rank
and the added rows are independent on its kernel. D bounds the unnormalized minors. -/
def Admissible (D : ℕ) (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) : Prop :=
  TU T ∧ LinearIndependent ℚ (overQ (T.fromRows F)).row ∧ DeltaModular (T.fromRows F) D

/-- Section 17.4. The set 𝒜 of word levels and zero. -/
def wordLevels (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ) :
    Set (Fin k → ℤ) :=
  insert 0 (F.mulVec '' {x | Word T x})

/-- Theorem 17.10. The kernel meets the box with margin ϑ. -/
def Margin (T : Matrix (Fin m) (Fin n) ℤ) (ϑ : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, realMat T *ᵥ x = 0 ∧ ∀ i, ϑ ≤ x i ∧ x i ≤ 1 - ϑ

/-- Theorems 17.10(3) and 17.11(ii). Round a small real kernel point with
level divisible by s, preserving that level. -/
def Rounding (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, realMat T *ᵥ x = 0 → (∀ i, 0 ≤ x i ∧ x i ≤ ρ) →
    ∀ v : Fin k → ℤ, realMat F *ᵥ x = intVec ℝ (s • v) → s • v ∈ wordLevels T F

/-- Theorem 17.10(3). Both constants are uniform across the indicated ranks. -/
def UniformRounding (k D : ℕ) : Prop :=
  ∃ (ρ : ℝ) (s : ℕ), 0 < ρ ∧ 1 ≤ s ∧ ∀ {r n m : ℕ}
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ r → r ≤ k → Admissible D T F → Rounding T F ρ s

end GroupOptimization.DeltaModularIP.StableBox
