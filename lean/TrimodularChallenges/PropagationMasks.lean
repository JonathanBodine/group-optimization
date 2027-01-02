module

public import TrimodularChallenges.Propagation

/-! # Lemma 6.4 and Claim 6.C · Masks and a strict gap -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset Function
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

/-- Simultaneous unit minima at distinct sites, allowing ties. -/
def Minima {τ : Type} (p : τ → A.ι) (u : τ → Fin A.n → ℝ) (P : A.Cost) : Prop :=
  (∀ t, p t ∈ A.I) ∧ Injective p ∧ (∀ t, u t ∈ A.liftsAt (p t)) ∧
    A.Free P ∧ ∀ t, A.Lower P (p t) (P (u t))

def Selection {τ : Type} (p : τ → A.ι) (u : τ → Fin A.n → ℝ) : Prop :=
  ∃ c, A.GenericCost c ∧ A.Minima p u c

/-- An extreme tangent direction preserving the sites, normalized to one
on an active position. Active rows that remain zero cut out its line. -/
def ExtremeDirection (x d : Fin A.n → ℝ) : Prop :=
  (∀ i ∈ A.I, A.positionRow i d = 0) ∧
  (∀ i, A.positionRow i x = 0 → 0 ≤ A.positionRow i d) ∧
  (∃ i, A.positionRow i x = 0 ∧ A.positionRow i d = 1) ∧
  ∀ y, (∀ i ∈ A.I, A.positionRow i y = 0) →
    (∀ i, A.positionRow i x = 0 → A.positionRow i d = 0 → A.positionRow i y = 0) →
    ∃ t : ℝ, y = t • d

def CenteredPair (P : A.Cost) (i j : A.ι) : Prop :=
  (∃ k, P = A.center k ∧ A.Free P ∧ A.Universal P i ∧ A.Universal P j) ∨
  (((∃ k l, P = A.center k - A.center l) ∨ (∃ k l m, P = A.triple k l m)) ∧
    A.Certifies P i j)

def Obstructed (P : A.Cost) : Prop :=
  ∃ i ∈ A.I, ∃ j ∈ A.I, i ≠ j ∧ A.Certifies P i j ∧ ¬ A.Single i j

def hitCount (k l m : A.κ) (x : Fin A.n → ℝ) : ℝ :=
  (if A.center k x = 2/3 then 1 else 0) +
  (if A.center l x = 2/3 then 1 else 0) +
  (if A.center m x = 2/3 then 1 else 0)

end SiteSystem

/-- The original certified pair and every other positive pair are covered.
Counting the three slots separately preserves repetitions. -/
def MinimizingMasks : Prop :=
  ∀ A : SiteSystem, A.Local → A.NoTwo → ∀ k l m,
    let P := A.triple k l m
    A.Obstructed P →
    ∀ {τ : Type} (p : τ → A.ι) (u : τ → Fin A.n → ℝ), A.Selection p u → A.Minima p u P →
      ∀ s t, s ≠ t → A.Lower P (p s) 1 → A.Lower P (p t) 1 →
        A.UnitMin P (p s) 1 ∧ A.UnitMin P (p t) 1 ∧
        A.hitCount k l m (u s) = 2 ∧ A.hitCount k l m (u t) = 2 ∧
        ∀ j ∈ ({k,l,m} : Finset A.κ),
          (A.center j (u s) = 2/3 ↔ A.center j (u t) = 2/3) ∧
          (A.center j (u s) = 2/3 → ∃ d, A.ExtremeDirection (u s) d ∧ P d = 0 ∧ A.center j d = -1) ∧
          (A.center j (u t) = 2/3 → ∃ d, A.ExtremeDirection (u t) d ∧ P d = 0 ∧ A.center j d = -1)

/-- One triple ray beats every sum of three lifts by at least one,
including an independently minimizing sum. -/
def MarkedTripleGap : Prop :=
  ∀ A : SiteSystem, A.Local → A.NoTwo →
    ∀ (p : Fin 3 → A.ι) (P : A.Cost), (∀ t, p t ∈ A.I) → Injective p →
    A.Marked (univ.image p) → A.CenteredPair P (p 0) (p 1) →
    (∃ r, PrimitiveExtremeRay A.D r ∧ A.footprint r = univ.image p ∧
      ∀ u : Fin 3 → Fin A.n → ℝ, (∀ t, u t ∈ A.liftsAt (p t)) →
        P (realVec r) + 1 ≤ P (∑ t, u t)) ∧
    ∀ u, A.Selection p u → A.Minima p u P →
      (∀ j s t, s ≠ t → A.center j (u s) = 2/3 → A.center j (u t) = 2/3 →
        ∀ a, A.center j (u a) = 2/3) ∧ (∀ i, ¬∀ t, A.positionRow i (u t) = 1)

end GroupOptimization.TrimodularIP
