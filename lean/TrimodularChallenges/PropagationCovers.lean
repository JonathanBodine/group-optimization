module

public import TrimodularChallenges.PropagationCross
public import TrimodularChallenges.ProjectionCovers

/-! # Lemmas 6.8–6.10 · Differences and covers -/
@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

/-- Retain the oriented terms with strictly positive right-hand side. -/
def positivePart (q : A.Side → ℤ) (y : Fin A.n → ℝ) : ℝ :=
  ∑ a, if 0 < A.limit a then (q a : ℝ) * (A.inequalities *ᵥ y) a else 0

def HasUnlinkedPair (S : Finset A.ι) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ A.Hit {i,j}

def CrossingOn (U : Finset A.ι) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ ∃ x y r, A.Crossing i j x y r ∧
    ((∀ T ⊆ U, ¬ A.Marked T) ∨ ∃ m, A.center m (realVec r) = 1)

end SiteSystem

/-- Lemma 6.8. Maximality tests adding each site outside the positive set. -/
def DifferenceAtTwoVertices : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → ∀ q, A.Minimal q → A.bound q = 1 →
    let S := A.positiveSites q
    A.HasUnlinkedPair S → (∀ a ∈ A.I, a ∉ S → ¬ A.Covered (insert a S)) →
    ∀ r, A.RecessionRay r → (∃ m, A.center m (realVec r) = 1) →
    ∀ P, A.Match P r → (∀ y, A.positivePart q y = P y) →
      (∀ i ∈ S, A.UnitMin P i 1) ∧ (∀ i ∈ A.I, i ∉ S → A.UnitMin P i (-1)) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ A.I, ¬ A.Marked {i,j,a}

/-- Lemma 6.9. Sites outside U are fixed to zero. A crossing of either
type on all sites in a global minimizer forces weight at most two. -/
def TwoCoversAtCrossing : Prop :=
  (∀ A : SiteSystem, A.Local → A.Excludes → ∀ U ⊆ A.I, A.CrossingOn U →
    ∃ S T, S ⊆ U ∧ T ⊆ U ∧ A.Covered S ∧ A.Covered T ∧
      A.HasUnlinkedPair S ∧ A.HasUnlinkedPair T ∧ U ⊆ S ∪ T) ∧
  (∀ A : SiteSystem, A.GloballyMinimizing → A.CrossingOn A.I → A.Wstar ≤ 2)

/-- Lemma 6.10. The bound is absolute as soon as Wstar exceeds two. -/
def BoundedUnlinkedCovers : Prop :=
  ∃ N : ℕ, ∀ A : SiteSystem, A.GloballyMinimizing → 2 < A.Wstar →
    ∀ S, A.Covered S → A.HasUnlinkedPair S → S.card ≤ N

end GroupOptimization.TrimodularIP
