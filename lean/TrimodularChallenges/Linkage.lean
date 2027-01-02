module

public import TrimodularChallenges.Positions

/-!
# Complete linkage and its exclusion (Theorems 6.12 and 7.1)

All physical quantities are expressed in the chart at the chosen origin.
In these coordinates the physical lattice consists of the integral points
of residue two. Dimensions and row labels can change at every index.
-/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Filter Finset
open scoped Classical

structure SiteSystem where
  ι : Type
  κ : Type
  [positions : Fintype ι]
  [loose : Fintype κ]
  n : ℕ
  D : Matrix ι (Fin n) ℤ
  F : Matrix κ (Fin n) ℝ
  γ : Fin n → ℤ
  I : Finset ι
  μ : Fin n → ℝ

namespace SiteSystem

attribute [instance] positions loose

variable (A : SiteSystem)

def Wstar : ℝ := ∑ i ∈ A.I, (realMat A.D *ᵥ A.μ) i

def Lift (i : A.ι) (r : Fin A.n → ℤ) : Prop :=
  PrimitiveExtremeRay A.D r ∧ (A.D *ᵥ r) i = 1 ∧
    ∀ j ∈ A.I, j ≠ i → (A.D *ᵥ r) j = 0

/-- The two physical slacks at each original row, including the 1/3 shift. -/
def physicalSlack (a : (A.ι ⊕ A.κ) × Bool) (y : Fin A.n → ℝ) : ℝ :=
  let t := a.1.elim (fun i ↦ (realMat A.D *ᵥ y) i) (fun j ↦ 1/3 + (A.F *ᵥ y) j)
  if a.2 then 1 - t else t

def slackSum (q : (A.ι ⊕ A.κ) × Bool → ℤ) (y : Fin A.n → ℝ) : ℝ :=
  ∑ a, (q a : ℝ) * A.physicalSlack a y

/-- The physical rows generate the dual lattice. Under slab exclusion the
thirds grid therefore picks out precisely the denominator-three vertices. -/
def ThirdVertex (v : Fin A.n → ℝ) : Prop :=
  InQ3 A.D A.F v ∧
  (∀ d, InQ3 A.D A.F (v+d) → InQ3 A.D A.F (v-d) → d = 0) ∧
  ∀ a, ∃ k : ℤ, 3 * A.physicalSlack a v = (k : ℝ)

/-- H1–H3 of §5. The lifts certify row independence by giving unit
coordinate vectors. The point μ has the interior and grid bounds for C = 13.
A nonnegative slack sum vanishes at a vertex exactly when all its terms
with positive multiplicity are tight there. -/
structure GloballyMinimizing : Prop where
  rows : MassRows A.D A.F A.γ
  lifts : ∀ i ∈ A.I, ∃ r, A.Lift i r
  character : ∀ r, (3:ℤ) ∣ (∑ i ∈ A.I, (A.D *ᵥ r) i) - A.γ ⬝ᵥ r
  excludes : ∀ r, InQ3 A.D A.F (realVec r) → ¬ TargetResidue A.γ r
  interior : ∀ a, 1/78 ≤ A.physicalSlack a A.μ
  grid : ∀ a, ∃ k : ℤ, 234 * A.physicalSlack a A.μ = (k : ℝ)
  minimum : ∀ v, A.ThirdVertex v → ∀ q, 0 ≤ q → A.slackSum q v = 0 →
    (∀ r, TargetResidue A.γ r → ∃ k : ℤ, A.slackSum q (realVec r) = 2 + 3 * (k : ℝ)) →
    A.Wstar ≤ A.slackSum q A.μ

/-- The equivalent pair criterion in §5. A free centered row universally
hits both sites. The values are specified on lifts only. -/
def Linked (i j : A.ι) : Prop :=
  ∃ a : A.κ, (∀ y, 0 ≤ realMat A.D *ᵥ y → (∀ k ∈ A.I, (realMat A.D *ᵥ y) k = 0) →
    0 ≤ -(A.F *ᵥ y) a) ∧
    ∀ k ∈ ({i,j} : Finset A.ι), ∀ r, A.Lift k r → -(A.F *ᵥ realVec r) a = 2/3

def AllLinked : Prop := ∀ i ∈ A.I, ∀ j ∈ A.I, i ≠ j → A.Linked i j

end SiteSystem

def CompleteLinkage : Prop :=
  ∀ A : ℕ → SiteSystem, (∀ t, (A t).GloballyMinimizing) →
    Tendsto (fun t ↦ (A t).Wstar) atTop atTop → ∀ᶠ t in atTop, (A t).AllLinked

def ExclusionOfCompleteLinkage : Prop :=
  ¬ ∃ A : ℕ → SiteSystem, (∀ t, (A t).GloballyMinimizing) ∧
    Tendsto (fun t ↦ (A t).Wstar) atTop atTop ∧ ∀ t, (A t).AllLinked

end GroupOptimization.TrimodularIP
