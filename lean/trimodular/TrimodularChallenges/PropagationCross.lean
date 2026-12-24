module

public import TrimodularChallenges.PropagationMasks

/-! # Lemmas 6.6 and 6.7 · Adjacent directions, crossings and matches -/
@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

def RecessionRay (r : Fin A.n → ℤ) : Prop :=
  PrimitiveExtremeRay A.D r ∧ ∀ i ∈ A.I, A.positionRow i (realVec r) = 0

def sameFiber (x y : Fin A.n → ℝ) : Prop :=
  (∀ i ∈ A.I, A.positionRow i (y-x) = 0) ∧ 0 ≤ realMat A.D *ᵥ y

/-- Minimize f on a minimizing face for c. Taking c = 0 includes the full fiber. -/
def ExposedRay (x d : Fin A.n → ℝ) : Prop :=
  ∃ c f : A.Cost, A.FiberMinimum c x ∧
    (∀ y, A.sameFiber x y → c y = c x → f x ≤ f y) ∧
    ∀ y, A.sameFiber x y ∧ c y = c x ∧ f y = f x ↔
      ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d

def Crossing (i j : A.ι) (x y : Fin A.n → ℝ) (r : Fin A.n → ℤ) : Prop :=
  A.RecessionRay r ∧
  (∃ c, A.GenericCost c ∧ A.Free c ∧ (x ∈ A.liftsAt i ∧ A.Lower c i (c x)) ∧
    (y ∈ A.liftsAt j ∧ A.Lower c j (c y))) ∧
  A.ExposedRay (x+y) (realVec r) ∧
  (∃ k, A.center k x = 2/3 ∧ A.center k y = -1/3 ∧ A.center k (realVec r) = -1) ∧
  (∃ l, A.center l y = 2/3 ∧ A.center l x = -1/3 ∧ A.center l (realVec r) = -1)

def Match (P : A.Cost) (r : Fin A.n → ℤ) : Prop :=
  ∃ k l, P = A.center k - A.center l ∧ A.center k (realVec r) = -1 ∧ A.center l (realVec r) = -1

end SiteSystem

/-- Lemma 6.6. The three indices 0,1,2 correspond to p,y,z. The crossing
in (b) uses the two prescribed lifts of y,z. -/
def AdjacentDirections : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → ∀ k l m, let P := A.triple k l m
    A.Obstructed P →
    ((A.Free (A.center k) → A.Free (A.center l) → A.Free (A.center m) →
      ∀ i ∈ A.I, ∀ j ∈ A.I, A.Lower P i 1 → A.UnitMin P j (-1) → ¬ A.Certificate i j) ∧
    ∀ (p : Fin 3 → A.ι) u a b c, let Q := A.triple a b c
      ¬ A.Marked (univ.image p) → A.Selection p u → A.Minima p u P → A.Minima p u Q →
      A.Lower P (p 0) 1 → A.Lower P (p 1) 1 → A.UnitMin P (p 2) (-1) →
      A.Certifies Q (p 0) (p 2) → ¬ A.Single (p 0) (p 2) → A.UnitMin Q (p 1) (-1) →
      ∃ r, A.Crossing (p 1) (p 2) (u 1) (u 2) r)

/-- Lemma 6.7. Any common negative ray works in (a). In (b) the
match represents the actual certificate form, on the same ray. -/
def CrossingsAndMatches : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes →
  (∀ i ∈ A.I, ∀ j ∈ A.I, i ≠ j → ¬ A.Single i j → ∀ k l,
    let P := A.center k - A.center l
    A.Certifies P i j →
    let both := fun r ↦ A.RecessionRay r ∧
      A.center k (realVec r) = -1 ∧ A.center l (realVec r) = -1
    (∃ r, both r) ∧
    ∀ r, both r → ∀ z ∈ A.I, (∃ y ∈ A.liftsAt z, P y < 0) →
      ∀ b ∈ A.I, A.UnitMin P b 1 → ∃ x y, A.Crossing b z x y r) ∧
  (∀ i ∈ A.I, ∀ j ∈ A.I, i ≠ j → ∀ x y r, A.Crossing i j x y r →
    ¬ A.Single i j ∧ ∀ P, A.UnitShape P → A.Certifies P i j → A.Match P r)

end GroupOptimization.TrimodularIP
