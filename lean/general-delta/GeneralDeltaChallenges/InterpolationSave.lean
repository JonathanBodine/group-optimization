import GeneralDeltaChallenges.InterpolationPrepare

/-! # A projection preserving the obstruction after one or two pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def clip (C : Set I) : Bits I →ₗ[ZMod 2] Bits I where
  toFun := C.indicator
  map_add' := by intro x y; ext i; by_cases h : i ∈ C <;> simp [h]
  map_smul' := by intro a x; ext i; by_cases h : i ∈ C <;> simp [h]

def foldPair (C : Set I) (a b c : I) : Bits I →ₗ[ZMod 2] Bits I :=
  clip C + ((LinearMap.proj a : Bits I →ₗ[ZMod 2] ZMod 2) +
    LinearMap.proj b).smulRight (Pi.single c 1)

def FoldCost : Prop :=
  ∀ {I : Type} [Fintype I] (C : Set I) (a b c : I),
    a ∉ C → b ∉ C → ∀ x, wt (foldPair C a b c x) ≤ wt x

def SaveWitness : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I) (R : Set J) (C : Set I)
    (X : Set J) (u : Bits I) (p : ℕ), Prepared f R C X u p → 2 ≤ X.ncard →
    ∀ i ∈ X, ∀ j ∈ X, ∀ e, wt (e - (u + (f i + f j))) + p ≤ 2 →
    ∃ h : Bits I →ₗ[ZMod 2] Bits I, (∀ x, wt (h x) ≤ wt x) ∧
      (∀ l ∈ R, h (f l) = clip C (f l)) ∧ h (f i) = h e ∧ h (f j) = h e

def ShiftCost : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f g : J → Bits I) (R : Set J)
    (C : Set I) (V : Space I) (h : Bits I →ₗ[ZMod 2] Bits I),
    (∀ x, wt (h x) ≤ wt x) → (∀ l ∈ R, h (f l) = clip C (f l)) →
    (∀ l ∈ R, h (g l - f l) ∈ V.map h) →
    fits g R Set.univ V → fits f R C (V.map h)

end GroupOptimization.GeneralDeltaIP.Interpolation
