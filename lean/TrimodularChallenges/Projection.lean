module

public import TrimodularChallenges.Linkage

/-! # The site projection and small cone fibers, §5 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset Function
open scoped Classical

namespace SiteSystem

variable (A : SiteSystem)

/-- H1. Unit lifts witness independence of the site rows. -/
structure Local : Prop where
  rows : MassRows A.D A.F A.γ
  lifts : ∀ i ∈ A.I, ∃ r, A.Lift i r
  character : ∀ r, (3:ℤ) ∣ (∑ i ∈ A.I, (A.D *ᵥ r) i) - A.γ ⬝ᵥ r

def Excludes : Prop := ∀ r, InQ3 A.D A.F (realVec r) → ¬ TargetResidue A.γ r

def footprint (r : Fin A.n → ℤ) := A.I.filter fun i ↦ (A.D *ᵥ r) i ≠ 0

def Marked (S : Finset A.ι) : Prop :=
  S.card = 3 ∧ ∃ r, PrimitiveExtremeRay A.D r ∧ A.footprint r = S

def NoTwo : Prop := ∀ r, PrimitiveExtremeRay A.D r → (A.footprint r).card ≠ 2

def fiber (S : Finset A.ι) : Set (Fin A.n → ℝ) :=
  {y | 0 ≤ realMat A.D *ᵥ y ∧ ∀ i ∈ A.I, (realMat A.D *ᵥ y) i = if i ∈ S then 1 else 0}

def liftsAt (i : A.ι) : Set (Fin A.n → ℝ) := {y | ∃ r, A.Lift i r ∧ realVec r = y}

/-- Site vectors have arbitrary padding outside I. -/
def projects (x : A.ι → ℝ) : Prop :=
  ∃ y, InQ3 A.D A.F y ∧ ∀ i ∈ A.I, (realMat A.D *ᵥ y) i = x i

abbrev Side := (A.ι ⊕ A.κ) × Bool

def inequalities : Matrix A.Side (Fin A.n) ℝ :=
  Matrix.of fun a j ↦ if a.2 then stacked A.D A.F a.1 j else -stacked A.D A.F a.1 j

def limit : A.Side → ℝ
  | (.inl _,true) => 1
  | (.inl _,false) => 0
  | (.inr _,true) => 2/3
  | (.inr _,false) => 1/3

/-- All multipliers cancelling the columns of directions with Xy = 0. -/
def cancellations : Submodule ℝ (A.Side → ℝ) where
  carrier := {x | ∀ y ∈ (LinearMap.ker (mulVecLin ((realMat A.D).submatrix
    (Subtype.val : A.I → A.ι) id))).map A.inequalities.mulVecLin, x ⬝ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [add_dotProduct,hx z hz,hy z hz,add_zero]
  smul_mem' := by
    intro t x hx z hz
    rw [smul_dotProduct,hx z hz,smul_zero]

def Minimal (q : A.Side → ℤ) : Prop := Circuit A.cancellations q ∧ 0 ≤ q

def bound (q : A.Side → ℤ) := realVec q ⬝ᵥ A.limit

/-- Evaluate on a unit lift. The fallback is unreachable under H1. -/
def coefficient (q : A.Side → ℤ) (i : A.I) : ℝ :=
  if h : ∃ r, PositionRay A.D r ∧ (A.D *ᵥ r) i = 1 ∧
      ∀ j ∈ A.I, j ≠ i.val → (A.D *ᵥ r) j = 0 then
    realVec q ⬝ᵥ (A.inequalities *ᵥ realVec h.choose)
  else 0

def normal (q : A.Side → ℤ) (i : A.ι) :=
  if hi : i ∈ A.I then A.coefficient q ⟨i,hi⟩ else 0

def Hit (S : Finset A.ι) : Prop :=
  S ⊆ A.I ∧ ∃ q, A.Minimal q ∧ A.bound q = 1/3 ∧ ∀ i : A.I, i.val ∈ S → A.coefficient q i = 2/3

def Covered (S : Finset A.ι) : Prop :=
  S ⊆ A.I ∧ ∃ q, A.Minimal q ∧ A.bound q = 1 ∧ ∀ i : A.I, i.val ∈ S → A.coefficient q i = 1

end SiteSystem

/-- Lemma 5.7. The real nonnegative multipliers of minimal support
normalize to the primitive binary vectors used in the projection. -/
def ProjectionInequalities : Prop :=
  ∀ A : SiteSystem, A.Local →
    (∀ x, A.projects x ↔ ∀ q, A.Minimal q →
      A.coefficient q ⬝ᵥ (fun i : A.I ↦ x i) ≤ A.bound q) ∧
    (∀ x ∈ A.cancellations, 0 ≤ x → x ≠ 0 →
      (∀ y ∈ A.cancellations, 0 ≤ y → y ≠ 0 →
        support y ⊆ support x → support y = support x) →
      ∃ q, A.Minimal q ∧ (∀ a, q a = 0 ∨ q a = 1) ∧ ∃ t : ℝ, 0 < t ∧ x = t • realVec q) ∧
    (∀ q, A.Minimal q → (∀ a, q a = 0 ∨ q a = 1) ∧
      (∀ i : A.I, ∃ a b : ℤ, 3 * A.coefficient q i = (a : ℝ) ∧ 3 * A.bound q = (b : ℝ) ∧
        (3:ℤ) ∣ b - 2*a ∧ -3 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ (b = 0 → a ≤ 0)) ∧
      ∀ i j, ∃ t : ℤ, A.coefficient q i - A.coefficient q j = (t : ℝ)) ∧
    (A.Excludes →
      (∀ S ⊆ A.I, S.card % 3 = 2 → ¬ A.projects (fun i ↦ if i ∈ S then 1 else 0)) ∧
      ∀ i ∈ A.I, ∀ j ∈ A.I, i ≠ j → A.Hit {i,j} ∨ A.Covered {i,j})

/-- Claim 5.A. Only the Minkowski formula needs the two-site exclusion. -/
def SmallConeFibers : Prop :=
  ∀ A : SiteSystem, A.Local →
    (∀ i ∈ A.I, (A.fiber {i}).extremePoints ℝ = A.liftsAt i) ∧
    (A.NoTwo → ∀ S ⊆ A.I, S.card ≤ 3 → ¬ A.Marked S →
      ∀ x, x ∈ A.fiber S ↔ ∃ y ∈ A.fiber ∅, ∃ u : A.ι → Fin A.n → ℝ,
        (∀ i ∈ S, u i ∈ convexHull ℝ (A.liftsAt i)) ∧ y + ∑ i ∈ S, u i = x)

end GroupOptimization.TrimodularIP
