module

public import TrimodularChallenges.Chart

/-!
# Row sets, bit patterns, and the two outputs in Lemma 3.3

The dependence is given on all row indices, with zero coefficients
off J. Testing it on every integer column vector is equivalent to
testing each column modulo p. The LP objective need not be rounded.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Function Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} (X : UnitBox ι n)

/-- A nonzero modular dependence supported on J. -/
structure Dependence (J : Finset ι) (p : ℤ) (μ : ι → ℤ) : Prop where
  supported : ∀ i, i ∉ J → μ i = 0
  nonzero : ∃ i, ¬ p ∣ μ i
  kills : ∀ x : Fin n → ℤ, p ∣ μ ⬝ᵥ (X.Q *ᵥ x)

/-- Data of the first paragraph of Lemma 3.3(a), with the dependence
witness made explicit. Rational inputs are a special case. -/
structure CloseRows (u : Fin n → ℝ) (K : ℕ) (J : Finset ι) (p : ℤ) (μ : ι → ℤ) : Prop where
  prime : p = 2 ∨ p = 3
  independent : LinearIndepOn ℝ (realMat X.Q).row (J : Set ι)
  dependence : X.Dependence J p μ
  distance : (∑ i ∈ J, min (X.slack u i) (1 - X.slack u i)) ≤ (K : ℝ)

def Pattern (J : Finset ι) (b : ι → ℤ) : Prop := ∀ i ∈ J, b i = 0 ∨ b i = 1

def Compatible (J : Finset ι) (p : ℤ) (μ b : ι → ℤ) : Prop :=
  (∀ i ∈ J, i ∈ X.fixed → b i = 0) ∧ p ∣ μ ⬝ᵥ (b - X.a)

def Face (J : Finset ι) (b : ι → ℤ) (x : Fin n → ℝ) : Prop :=
  X.Feasible x ∧ ∀ i ∈ J, X.slack x i = b i

def Qualifies (ℓ : Fin n → ℤ) (t : ℤ) (x : Fin n → ℤ) : Prop :=
  X.Feasible (realVec x) ∧ t ≤ ℓ ⬝ᵥ x

def MarginOne (u : Fin n → ℝ) (ℓ : Fin n → ℤ) (t : ℤ) (α : ι → ℤ) : Prop :=
  (∀ i, α i = -1 ∨ α i = 0 ∨ α i = 1) ∧
  ∀ x, X.Qualifies ℓ t x → 1 ≤ realVec α ⬝ᵥ (X.slack (realVec x) - X.slack u)

/-- LP branch specification. There is no objective threshold in this LP.
Its vertex can be taken in the full box since the imposed equations
specify a face. -/
def FaceAnswer (ℓ : Fin n → ℤ) (J : Finset ι) (b : ι → ℤ) :
    Option (Fin n → ℝ) → Prop
  | none => ∀ x, ¬X.Face J b x
  | some v => X.Face J b v ∧ X.Vertex v ∧
    ∀ x, X.Face J b x → realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v

def PointOrCut (u : Fin n → ℝ) (ℓ : Fin n → ℤ) (t : ℤ) :
    (Fin n → ℤ) ⊕ (ι → ℤ) → Prop :=
  Sum.elim (X.Qualifies ℓ t) (X.MarginOne u ℓ t)

end GroupOptimization.TrimodularIP.UnitBox
