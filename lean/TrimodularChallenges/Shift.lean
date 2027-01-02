module

public import TrimodularChallenges.Propagation

/-! # Claim 6.D · An origin shift along a recession ray -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Finset
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

/-- The new coordinates y represent the old point v + L y. Both
directions of the slack correspondence allow repeated inequalities.
Sites are identified by e, with no identification of individual lifts. -/
structure OriginMap (B : SiteSystem) (v : Fin A.n → ℝ) where
  L : (Fin B.n → ℝ) ≃ₗ[ℝ] (Fin A.n → ℝ)
  e : A.I ≃ B.I
  common : v + L B.μ = A.μ
  forward : ∀ b, ∃ a, ∀ y, B.physicalSlack b y = A.physicalSlack a (v + L y)
  backward : ∀ a, ∃ b, ∀ y, A.physicalSlack a (v + L y) = B.physicalSlack b y
  lattice : ∀ y, (∃ r, realVec r = y ∧ TargetResidue B.γ r) ↔
    ∃ r, realVec r = v + L y ∧ TargetResidue A.γ r
  site : ∀ y (i : A.I), (realMat B.D *ᵥ y) (e i) = (realMat A.D *ᵥ (v + L y)) i
  projection : ∀ (x : A.ι → ℝ) (x' : B.ι → ℝ), (∀ i : A.I, x' (e i).val = x i.val) → (A.projects x ↔ B.projects x')
  hit : ∀ S ⊆ A.I, ∀ T ⊆ B.I, (∀ i : A.I, (e i).val ∈ T ↔ i.val ∈ S) → (A.Hit S ↔ B.Hit T)
  exactRows : ∀ b : ℝ, 0 < b → ∀ g : A.I → ℝ,
    (∃ q, A.Minimal q ∧ A.bound q = b ∧ ∀ i : A.I, A.coefficient q i = g i) ↔
    (∃ t, B.Minimal t ∧ B.bound t = b ∧ ∀ i : A.I, B.coefficient t (e i) = g i)
  minimum : A.GloballyMinimizing → B.GloballyMinimizing ∧ B.Wstar = A.Wstar

variable {A} {B : SiteSystem} {v : Fin A.n → ℝ}

def OriginMap.Correspond (m : A.OriginMap B v) (S : Finset A.ι) (T : Finset B.ι) : Prop :=
  S ⊆ A.I ∧ T ⊆ B.I ∧ ∀ i : A.I, (m.e i).val ∈ T ↔ i.val ∈ S

/-- A cone fiber over arbitrary site readings. -/
def coneOver (A : SiteSystem) (x : A.ι → ℝ) : Set (Fin A.n → ℝ) :=
  {y | 0 ≤ realMat A.D *ᵥ y ∧ ∀ i ∈ A.I, (realMat A.D *ᵥ y) i = x i}

/-- The five changes of row type and sign, including freeness when
the centered row annihilates the displacement. -/
def OriginMap.RowChanges (m : A.OriginMap B v) (d : Fin A.n → ℝ) : Prop :=
  (∀ i, (A.positionRow i d = 0 → ∃ j, ∀ y, B.positionRow j y = A.positionRow i (m.L y)) ∧
    (A.positionRow i d = 1 → ∃ j, ∀ y, B.center j y = -A.positionRow i (m.L y))) ∧
  ∀ j, (A.center j d = 1 → ∃ i, ∀ y, B.positionRow i y = -A.center j (m.L y)) ∧
    (A.center j d = -1 → ∃ i, ∀ y, B.center i y = -A.center j (m.L y)) ∧
    (A.center j d = 0 → ∃ i, (∀ y, B.center i y = A.center j (m.L y)) ∧
      (A.Free (A.center j) ↔ B.Free (B.center i)))

/-- Both cones project to the same set modulo the line of the shift.
The fiber identity applies to any linear image killing d, in particular
the quotient map. Minima refer to actual minimizers on the whole fiber. -/
def OriginMap.SameImages (m : A.OriginMap B v) (d : Fin A.n → ℝ) : Prop :=
  (∀ x, 0 ≤ realMat A.D *ᵥ x → ∃ y, 0 ≤ realMat B.D *ᵥ y ∧
    ∃ t : ℝ, 0 < t ∧ m.L y = x - t • d) ∧
  (∀ y, 0 ≤ realMat B.D *ᵥ y → ∃ x, 0 ≤ realMat A.D *ᵥ x ∧
    ∃ t : ℝ, 0 < t ∧ x = m.L y + t • d) ∧
  (∀ {W : Type} [AddCommGroup W] [Module ℝ W] (f : (Fin A.n → ℝ) →ₗ[ℝ] W), f d = 0 →
    ∀ (x : A.ι → ℝ) (x' : B.ι → ℝ), (∀ i : A.I, x' (m.e i).val = x i.val) →
      f '' A.coneOver x = (fun y ↦ f (m.L y)) '' B.coneOver x') ∧
  (∀ g : A.Cost, g d = 0 → ∀ (i : A.I) (a : ℝ),
    A.UnitMin g i a ↔ B.UnitMin (g.comp m.L.toLinearMap) (m.e i) a)

end SiteSystem

def RecessionShift : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes →
    ∀ d, PrimitiveExtremeRay A.D d → realVec d ∈ A.fiber ∅ →
    ∀ j, A.center j (realVec d) = 1 →
    let v := (1/3:ℝ) • realVec d
    InQ3 A.D A.F v ∧ (∀ y, InQ3 A.D A.F (v+y) → InQ3 A.D A.F (v-y) → y = 0) ∧
    ∑ i ∈ A.I, (realMat A.D *ᵥ v) i = 0 ∧
    ∃ B : SiteSystem, B.Local ∧ B.Excludes ∧ ∃ m : A.OriginMap B v,
      m.RowChanges (realVec d) ∧ m.SameImages (realVec d)

end GroupOptimization.TrimodularIP
