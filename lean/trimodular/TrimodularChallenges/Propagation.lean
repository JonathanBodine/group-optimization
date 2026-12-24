module

public import TrimodularChallenges.Border

/-! # Claims 6.A and 6.B · Free rows and marked triples -/

@[expose] public section
noncomputable section
namespace GroupOptimization.TrimodularIP
open Matrix Circuits Finset
open scoped Classical

namespace SiteSystem
variable (A : SiteSystem)

abbrev Cost := (Fin A.n → ℝ) →ₗ[ℝ] ℝ

def center (j : A.κ) : A.Cost := -{
  toFun := fun x ↦ A.F j ⬝ᵥ x
  map_add' := fun _ _ ↦ dotProduct_add _ _ _
  map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ }

def positionRow (i : A.ι) : A.Cost where
  toFun x := realMat A.D i ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def triple (k l m : A.κ) := A.center k + A.center l + A.center m

def Free (P : A.Cost) : Prop := ∀ y ∈ A.fiber ∅, 0 ≤ P y

def Universal (P : A.Cost) (i : A.ι) : Prop := ∀ r, A.Lift i r → P (realVec r) = 2/3

def Lower (P : A.Cost) (i : A.ι) (a : ℝ) : Prop := ∀ y ∈ A.fiber {i}, a ≤ P y

def UnitMin (P : A.Cost) (i : A.ι) (a : ℝ) : Prop :=
  A.Lower P i a ∧ ∃ y ∈ A.fiber {i}, P y = a

def Single (i j : A.ι) : Prop :=
  ∃ k, A.Free (A.center k) ∧ A.Universal (A.center k) i ∧ A.Universal (A.center k) j

/-- Position, difference and triple-sum forms have unit bound.
The single-row case is treated separately. -/
def UnitShape (P : A.Cost) : Prop :=
  (∃ d, P = A.positionRow d) ∨ (∃ k l, P = A.center k - A.center l) ∨
    ∃ k l m, P = A.triple k l m

def Certifies (P : A.Cost) (i j : A.ι) : Prop :=
  A.Free P ∧ A.Lower P i 1 ∧ A.Lower P j 1

def Certificate (i j : A.ι) : Prop :=
  A.Single i j ∨ ∃ P, A.UnitShape P ∧ A.Certifies P i j

end SiteSystem

/-- Claim 6.A (clm:freevalue). Freeness gives nonnegativity of P + H/3
on E. Vanishing there can fail, as recorded in the second clause. -/
def FreeRowMinimum : Prop :=
  (∀ A : SiteSystem, A.Local → A.Excludes → ∀ k, A.Free (A.center k) →
    (∀ y ∈ A.fiber ∅, 0 ≤ A.center k y + (∑ i ∈ A.I, A.positionRow i y) / 3) ∧
    ∀ x : A.ι → ℝ, (∀ i ∈ A.I, 0 ≤ x i) →
      let onFiber := fun y ↦ 0 ≤ realMat A.D *ᵥ y ∧ ∀ i ∈ A.I, (realMat A.D *ᵥ y) i = x i
      let eligible := fun W : Finset A.ι ↦ W ⊆ A.I ∧ (∀ i ∈ W, A.Universal (A.center k) i) ∧
        ∀ T ⊆ W, ¬ A.Marked T
      let score := fun W : Finset A.ι ↦ (∑ i ∈ W, x i) - (∑ i ∈ A.I, x i) / 3
      ∃ y W, onFiber y ∧ eligible W ∧ A.center k y = score W ∧
        (∀ z, onFiber z → A.center k y ≤ A.center k z) ∧ ∀ T, eligible T → score T ≤ score W) ∧
  ∃ A : SiteSystem, A.Local ∧ A.Excludes ∧ ∃ k, A.Free (A.center k) ∧
    ∃ y ∈ A.fiber ∅, A.center k y + (∑ i ∈ A.I, A.positionRow i y) / 3 = 1

/-- Claim 6.B (clm:five). Here the common row need not be free. -/
def FiveUniversalHits : Prop :=
  ∀ A : SiteSystem, A.Local → A.Excludes → ∀ S ⊆ A.I, ∀ k,
    (∀ i ∈ S, A.Universal (A.center k) i) →
    (∀ T ⊆ S, T.card = 5 → ∃ U ⊆ T, U.card = 3 ∧ ¬ A.Marked U) ∧
    (∀ T ⊆ S, T.card = 4 → ∀ U ⊆ T, U.card = 3 →
      (∀ V ⊆ T, V.card = 3 → V ≠ U → A.Marked V) → A.Marked U)

end GroupOptimization.TrimodularIP
