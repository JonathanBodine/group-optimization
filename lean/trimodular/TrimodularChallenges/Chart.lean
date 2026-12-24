module

public import TrimodularChallenges.Positions

/-!
# Lemma 3.2 · Coordinates at a fractional vertex

The vertex condition excludes every nondegenerate symmetric segment in
the LP relaxation. A row index is retained even if its vector coincides
with another constraint. The basis is chosen from the inward tight rows.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix
open scoped Classical

variable {ι : Type} {n : ℕ}

def IntegralPoint (x : Fin n → ℝ) : Prop := ∃ u : Fin n → ℤ, realVec u = x

/-- Divisibility states the least common denominator, including its minimality. -/
def LeastDenominator (x : Fin n → ℝ) (p : ℤ) : Prop :=
  0 < p ∧ IntegralPoint ((p : ℝ) • x) ∧
    ∀ d : ℤ, IntegralPoint ((d : ℝ) • x) → p ∣ d

/-- A single congruence on integer chart coordinates. Here u = Bv. -/
structure ChartTest (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℝ) (u : Fin n → ℤ)
    (p : ℤ) (H : Fin n → ℤ) : Prop where
  kills : ∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)
  nonzero : ¬ p ∣ H ⬝ᵥ u
  test : ∀ y : Fin n → ℤ, IntegralPoint (v + (realMat B)⁻¹ *ᵥ realVec y) ↔
    H ⬝ᵥ y ≡ -(H ⬝ᵥ u) [ZMOD p]

structure UnitBox (ι : Type) (n : ℕ) where
  Q : Matrix ι (Fin n) ℤ
  a : ι → ℤ
  fixed : Set ι

namespace UnitBox

variable (X : UnitBox ι n) (v : Fin n → ℝ)

def slack (i : ι) : ℝ := (X.a i : ℝ) + (realMat X.Q *ᵥ v) i

def Feasible : Prop :=
  (∀ i, 0 ≤ X.slack v i ∧ X.slack v i ≤ 1) ∧ ∀ i ∈ X.fixed, X.slack v i = 0

def Vertex : Prop :=
  X.Feasible v ∧ ∀ d, X.Feasible (v + d) → X.Feasible (v - d) → d = 0

abbrev Tight := {i : ι // X.slack v i = 0 ∨ X.slack v i = 1}
abbrev Loose := {i : ι // 0 < X.slack v i ∧ X.slack v i < 1}

/-- Inward orientation, with the original sign on fixed rows. -/
def tightMatrix : Matrix (X.Tight v) (Fin n) ℤ :=
  of fun i j ↦ if X.slack v i.val = 0 then X.Q i.val j else -X.Q i.val j

def basis (b : Fin n → X.Tight v) := (X.tightMatrix v).submatrix b id

def looseSign (i : X.Loose v) : ℤ := if X.slack v i.val = 1/3 then 1 else -1

def looseMatrix : Matrix (X.Loose v) (Fin n) ℤ :=
  of fun i j ↦ X.looseSign v i * X.Q i.val j

def looseValue (i : X.Loose v) : ℝ :=
  if X.slack v i.val = 1/3 then X.slack v i.val else 1 - X.slack v i.val

variable [Fintype ι]

/-- Conclusions for *any* choice of tight basis in Lemma 3.2. Field order
follows the manuscript, with D and u explicitly identified by equations. -/
structure Coordinates (B : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (X.Tight v) (Fin n) ℤ) (u : Fin n → ℤ) (p : ℤ) : Prop where
  origin : realMat B *ᵥ v = realVec u
  denom : LeastDenominator v p
  prime : p = 2 ∨ p = 3
  det : |B.det| = p
  positions : realMat D = realMat (X.tightMatrix v) * (realMat B)⁻¹
  tu : D.IsTotallyUnimodular
  identity : HasIdentityRows D
  minors : ∀ (s : ℕ) (I : Fin s → ι) (J : Fin s → Fin n),
    |((realMat X.Q * (realMat B)⁻¹).submatrix I J).det| ≤ 3 / (p : ℝ)
  congruence : ∃ H, ChartTest B v u p H
  looseTest : ∀ (i : X.Loose v) (σ : ℤ), |σ| = 1 →
    ∃ H, realVec H = ((p : ℝ) * σ) • (realMat X.Q * (realMat B)⁻¹) i.val ∧
      ChartTest B v u p H ∧
      ∀ r : Fin n → ℤ, Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3
  thirds : p = 3 → Nonempty (X.Loose v) →
    (∀ i, X.looseValue v i = 1/3) ∧
    ∃ γ, MassRows D (realMat (X.looseMatrix v) * (realMat B)⁻¹) γ ∧
      ∀ y : Fin n → ℤ, IntegralPoint (v + (realMat B)⁻¹ *ᵥ realVec y) ↔ TargetResidue γ y
  rays : ChartRays D

/-- Lemma 3.2 (lem:chart). The determinant bound is only at full order.
The first conjunct prevents vacuity by asserting existence of the basis. -/
def FractionalChart : Prop :=
  (∃ b, (X.basis v b).det ≠ 0) ∧
    ∀ b, (X.basis v b).det ≠ 0 → ∃ D u p, X.Coordinates v (X.basis v b) D u p

end UnitBox

def CoordinatesAtFractionalVertex : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} (X : UnitBox ι n) (v : Fin n → ℝ),
    (∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3) → X.Vertex v → ¬ IntegralPoint v →
      X.FractionalChart v

end GroupOptimization.TrimodularIP
