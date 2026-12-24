module

public import TrimodularChallenges.Caps

/-! # Universal hits and lift selections · Claims 7.B and 7.C -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset Function
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

def FreeRow (a : A.κ) : Prop := ∀ y ∈ A.fiber ∅, 0 ≤ -(A.F *ᵥ y) a

/-- The universal quantifier is over lifts. A positive recession slope
can change the reading away from the lifts on the same fiber. -/
def Through (a : A.κ) (i : A.ι) : Prop :=
  ∀ r, PrimitiveExtremeRay A.D r → A.footprint r = {i} → -(A.F *ᵥ realVec r) a = 2/3

def Spoke (S : Finset A.ι) (p i : A.ι) (a : A.κ) : Prop :=
  A.FreeRow a ∧ A.Through a p ∧ A.Through a i ∧
    ∀ j ∈ S, j ≠ i → ¬ A.Through a j

/-- A common exposing cost selects unique unit-fiber minima. The rows
in R all attain their minima there, possibly with ties. -/
def JointMinima {τ : Type} (R : Finset A.κ) (p : τ → A.ι) (u : τ → Fin A.n → ℝ) : Prop :=
  (∀ i, p i ∈ A.I) ∧ Injective p ∧ (∀ i, u i ∈ A.liftsAt (p i)) ∧
  (∃ c : (Fin A.n → ℝ) →ₗ[ℝ] ℝ,
    (∀ y ∈ A.fiber ∅, y ≠ 0 → 0 < c y) ∧
    ∀ i, ∀ y ∈ A.fiber {p i}, c (u i) ≤ c y ∧ (c (u i) = c y → y = u i)) ∧
  ∀ a ∈ R, ∀ i, ∀ y ∈ A.fiber {p i}, -(A.F *ᵥ u i) a ≤ -(A.F *ᵥ y) a

end SiteSystem

def SimultaneousMinimization : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → ∀ R : Finset A.κ,
    (∀ a ∈ R, A.FreeRow a) →
    (∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∃ i ∈ A.I, A.Through a i ∧ A.Through b i) →
    (∃ u, A.JointMinima R (Subtype.val : A.I → A.ι) u) ∧
    ∀ i : A.I, (∀ a ∈ R, A.Through a i) → ∀ x ∈ A.liftsAt i,
      ∃ u, A.JointMinima R (Subtype.val : A.I → A.ι) u ∧ u i = x

/-- The center has index 3. Indices 0, 1 and 2 are the private leaves. -/
def SpokeBound : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes →
    ∀ (p : Fin 4 → A.ι) (u : Fin 4 → Fin A.n → ℝ) (R : Finset A.κ),
    let S : Finset A.ι := {p 0,p 1,p 2}
    ¬ A.Marked S → A.JointMinima R p u →
    (∀ i ∈ S, ∃ a ∈ R, A.Spoke S (p 3) i a) →
    (∀ f, |(stacked A.D A.F *ᵥ (u 0 + u 1 + u 2)) f| ≤ 3/2) ∧
    ∀ j, ¬ (-(A.F *ᵥ u 0) j = 2/3 ∧ -(A.F *ᵥ u 1) j = 2/3 ∧ -(A.F *ᵥ u 2) j = 2/3)

end GroupOptimization.TrimodularIP
