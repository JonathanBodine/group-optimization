module

public import TrimodularChallenges.Mass

/-!
# Corollary 10.2 · Rounding prices at a new vertex

Each instance records the original slab, a position face and the currently
listed leaf terms. We use physical readings to define the tangent cone
and its tight lattice. No basis or rounding certificate is supplied.
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Filter
open scoped Classical

structure TangentInstance where
  ι : Type
  κ : Type
  τ : Type
  [positions : Fintype ι]
  [loose : Fintype κ]
  [terms : Fintype τ]
  n : ℕ
  D : Matrix ι (Fin n) ℤ
  F : Matrix κ (Fin n) ℝ
  γ : Fin n → ℤ
  S : Set ι
  v : Fin n → ℝ
  J : Finset ι
  ℓ : ι → ℝ
  r : τ → Fin n → ℤ
  w : τ → ℝ

namespace TangentInstance

attribute [instance] positions loose terms

variable (A : TangentInstance)

/-- Coordinates outside the position face are fixed to zero. -/
def onFace (y : Fin A.n → ℝ) : Prop :=
  Function.support (realMat A.D *ᵥ y) ⊆ A.S

/-- Inward derivatives of tight readings at v. Inactive rows contribute zero. -/
def tight (y : Fin A.n → ℝ) (i : A.ι ⊕ A.κ) : ℝ :=
  let M := (realMat A.D).fromRows A.F
  let u := i.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1/3) + (M *ᵥ A.v) i
  (if u = 0 then 1 else if u = 1 then -1 else 0) * (M *ᵥ y) i

def leafSum : (Fin A.n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ A.J, (LinearMap.proj i).comp (realMat A.D).mulVecLin

def oldPrice (y : Fin A.n → ℝ) : ℝ :=
  ∑ i, if (realMat A.D *ᵥ A.v) i = 0 then A.ℓ i * (realMat A.D *ᵥ y) i else 0

/-- A form need only take integer values on tight lattice steps of our face. -/
def integral (f : (Fin A.n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ y, A.onFace y → (∃ z, realVec z = A.tight y) → ∃ a : ℤ, f y = (a : ℝ)

def survives (E : Finset A.ι) (y : Fin A.n → ℝ) : Prop :=
  ∀ i ∈ E, (realMat A.D *ᵥ y) i = 0

def retained (E : Finset A.ι) : ℝ :=
  ∑ j, if A.survives E (realVec (A.r j)) then A.w j else 0

/-- Fractionality is relative to the physical lattice of residue two.
The leaf list only needs integral cone vectors, each with leaf sum one.
In particular those vectors need not be tangent at the new vertex. -/
structure Valid : Prop where
  rows : MassRows A.D A.F A.γ
  feasible : InQ3 A.D A.F A.v
  vertex : ∀ d, InQ3 A.D A.F (A.v+d) → InQ3 A.D A.F (A.v-d) → d = 0
  fractional : ¬ ∃ u, realVec u = A.v ∧ TargetResidue A.γ u
  face : A.onFace A.v
  leaves : ∀ i ∈ A.J, (realMat A.D *ᵥ A.v) i = 0
  prices : 0 ≤ A.ℓ
  weights : 0 ≤ A.w
  cone : ∀ j, 0 < A.w j → 0 ≤ A.D *ᵥ A.r j
  units : ∀ j, 0 < A.w j → A.leafSum (realVec (A.r j)) = 1
  budget : ∑ j, A.w j * A.oldPrice (realVec (A.r j)) ≤ 2

end TangentInstance

/-- A single global deletion per instance, acting on the full face
and the whole list. It preserves the vertex and a diverging weight. -/
def RoundedOnFace (A : ℕ → TangentInstance) (C ε : ℝ)
    (f : ∀ k, (Fin (A k).n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ E : ∀ k, Finset (A k).ι,
    (∀ k, (A k).survives (E k) (A k).v) ∧
    (∀ k y, (A k).onFace y → 0 ≤ (A k).tight y → (A k).survives (E k) y → 0 ≤ f k y) ∧
    (∀ k, ε * (∑ j, (A k).w j) - 2*C ≤ (A k).retained (E k)) ∧
    Tendsto (fun k ↦ (A k).retained (E k)) atTop atTop

def RoundingPrices : Prop :=
  ∀ (A : ℕ → TangentInstance) (C ε : ℝ), (∀ k, (A k).Valid) →
    0 ≤ C → 0 < ε → ε ≤ 1 → Tendsto (fun k ↦ ∑ j, (A k).w j) atTop atTop →
    (∀ f : ∀ k, (Fin (A k).n → ℝ) →ₗ[ℝ] ℝ, (∀ k, (A k).integral (f k)) →
      (∀ k y, (A k).onFace y → 0 ≤ (A k).tight y →
        -(1-ε) * (A k).leafSum y ≤ f k y + C * (A k).oldPrice y) →
      RoundedOnFace A C ε f) ∧
    (∀ t : ∀ k, (Fin (A k).n → ℝ) →ₗ[ℝ] ℝ, (∀ k, (A k).integral (t k - (A k).leafSum)) →
      (∀ k y, (A k).onFace y → 0 ≤ (A k).tight y →
        ε * (A k).leafSum y ≤ t k y + C * (A k).oldPrice y) →
      ∃ E : ∀ k, Finset (A k).ι,
        (∀ k, (A k).survives (E k) (A k).v) ∧
        (∀ k y, (A k).onFace y → 0 ≤ (A k).tight y → (A k).survives (E k) y →
          (A k).leafSum y ≤ t k y) ∧
        (∀ k, ε * (∑ j, (A k).w j) - 2*C ≤ (A k).retained (E k)) ∧
        Tendsto (fun k ↦ (A k).retained (E k)) atTop atTop)

end GroupOptimization.TrimodularIP
