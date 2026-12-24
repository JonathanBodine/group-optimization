module

public import TrimodularChallenges.Projection

/-! # Fixed anchors, unhit sites, partners and local covers, §5 -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Circuits Matrix Finset
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

def positiveSites (q : A.Side → ℤ) := A.I.filter fun i ↦ A.normal q i = 1

def hitSites (q : A.Side → ℤ) := A.I.filter fun i ↦ A.normal q i = 2/3

def unhitSites := A.I.filter fun i ↦ ¬ A.Hit {i}

/-- Test extremality in the projected coordinates only. -/
def projectedCorner (x : A.ι → ℝ) : Prop :=
  A.projects x ∧ ∀ y z, InQ3 A.D A.F y → InQ3 A.D A.F z →
    (∀ i ∈ A.I, (realMat A.D *ᵥ y) i + (realMat A.D *ᵥ z) i = 2 * x i) →
    ∀ i ∈ A.I, (realMat A.D *ᵥ y) i = x i

/-- The one-anchor case is represented by j = p. -/
def anchorPoint (p j i : A.ι) : ℝ :=
  2/3 * (if i = p then 1 else 0) + 1/3 * (if i = j then 1 else 0)

/-- The three possible positive-bound parts of a unit cover.
The centered rows are the negatives of the original loose rows. -/
def coverForm (g : (Fin A.n → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∃ d, ∀ y, g y = (realMat A.D *ᵥ y) d) ∨
  (∃ a b, ∀ y, g y = -(A.F *ᵥ y) a - (-(A.F *ᵥ y) b)) ∨
  ∃ a b c, ∀ y, g y = -(A.F *ᵥ y) a + (-(A.F *ᵥ y) b) + (-(A.F *ᵥ y) c)

end SiteSystem

/-- Lemma 5.8. Throughout §5, pair linkage means common membership
in a projected hit set. This convention also works without H2. -/
def AnchorCovers : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes →
    (∀ p ∈ A.I, ∀ j ∈ A.I, ¬ A.Hit {p,j} → (p ≠ j → A.Hit {p}) →
      A.projectedCorner (A.anchorPoint p j) ∧
      (∀ U ⊆ A.I, p ∉ U → j ∉ U →
        ¬ A.Covered (insert p (insert j U)) →
        (∀ R, R ⊂ U → A.Covered (insert p (insert j R))) →
        ∀ i ∈ U, ∀ q, A.Minimal q → A.bound q = 1 →
          (∀ k ∈ insert p (insert j (U.erase i)), A.normal q k = 1) → A.normal q i = -1) ∧
      (p ≠ j → ∀ S, A.Hit S → p ∈ S → A.Covered (insert j S))) ∧
    (∀ q, A.Minimal q → A.bound q = 1 →
      ∀ p ∈ A.positiveSites q, ∀ j ∈ A.positiveSites q, p ≠ j → ¬ A.Hit {p,j} →
        (∀ t, A.Minimal t → A.bound t = 1 → A.positiveSites q ⊆ A.positiveSites t →
          A.positiveSites t ⊆ A.positiveSites q) →
        ∀ i ∈ A.I, A.normal q i = 1 ∨ A.normal q i = -1)

/-- Claim 5.B, with the divergence consequence in uniform threshold form. -/
def UnhitSubsets : Prop :=
  (∀ A : SiteSystem, A.Local → A.Excludes → ∀ p ∈ A.unhitSites,
    ∃ P ⊆ A.unhitSites.erase p,
      ⌊(((A.unhitSites.card - 1 : ℕ) : ℝ) ^ ((1:ℝ)/3))⌋₊ ≤ 90 * P.card ∧
      A.Covered (insert p P)) ∧
  ∀ B : ℕ, ∃ N : ℕ, ∀ A : SiteSystem, A.Local → A.Excludes → N ≤ A.unhitSites.card →
    ∃ S ⊆ A.unhitSites, B ≤ S.card ∧ A.Covered S

/-- Lemma 5.9. Only the weight bound uses H3. -/
def PartnersAndWeight : Prop :=
  (∀ A : SiteSystem, A.Local → A.Excludes → ∀ p, A.Hit {p} →
    ∀ S ⊆ A.I, (∀ i ∈ S, ¬ A.Hit {p,i}) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → A.Covered {p,i,j}) → A.Covered (insert p S)) ∧
  (∀ A : SiteSystem, A.GloballyMinimizing → ∀ q, A.Minimal q → A.bound q = 1 →
    ∀ p ∈ A.positiveSites q, ∀ j ∈ A.positiveSites q, p ≠ j → ¬ A.Hit {p,j} →
      ∑ i ∈ A.positiveSites q, (realMat A.D *ᵥ A.μ) i ≤ (A.Wstar + 1)/3)

/-- Lemma 5.10. Here Linked expresses the single-row certificate
itself, without any appeal to a two-site exclusion. -/
def LocalUnitCover : Prop :=
  ∀ A : SiteSystem, A.Local → ∀ U ⊆ A.I,
    (∀ r, PrimitiveExtremeRay A.D r → A.footprint r ⊆ U → (A.footprint r).card ≤ 1) →
    ∀ i ∈ U, ∀ j ∈ U, ¬ A.Linked i j →
    ∀ g, A.coverForm g → (∀ y ∈ A.fiber ∅, 0 ≤ g y) →
      (∀ y ∈ A.fiber {i}, 1 ≤ g y) → (∀ y ∈ A.fiber {j}, 1 ≤ g y) →
      ∃ q, A.Minimal q ∧ A.bound q = 1 ∧ ∀ k ∈ U, ∃ y ∈ A.fiber {k},
        (∀ z ∈ A.fiber {k}, g y ≤ g z) ∧ g y ≤ A.normal q k

/-- Claim 5.C. No slab exclusion is assumed. -/
def SixHitSets : Prop :=
  ∀ A : SiteSystem, A.Local → ∀ p ∈ A.I, A.Hit {p} →
    ∃ Z : Finset (A.Side → ℤ), Z.card ≤ 6 ∧
      (∀ q ∈ Z, A.Minimal q ∧ A.bound q = 1/3 ∧ p ∈ A.hitSites q) ∧
      ∀ i ∈ A.I, i ≠ p → A.Hit {p,i} → ∃ q ∈ Z, i ∈ A.hitSites q

end GroupOptimization.TrimodularIP
