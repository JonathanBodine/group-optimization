import GeneralDeltaChallenges.GridBiclique

/-! # Uniform or distinct positions on a circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E T : Type}

/-- The same pair distinguishes every mask, or there is a distinct
witness for each mask, up to complementing that mask. -/
def ConstantPair (C : Set E) (M : T → Set E) (B : Set T) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ i ∈ B, (x ∈ M i ↔ y ∉ M i)

def DistinctUnits (C : Set E) (M : T → Set E) (B : Set T) : Prop :=
  ∃ p : T → E, Set.MapsTo p B C ∧ Set.InjOn p B ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (p i ∈ M i ↔ p j ∉ M i)

def Uniform (C : Set E) (M : T → Set E) (B : Set T) (common : Bool) : Prop :=
  if common then ConstantPair C M B else DistinctUnits C M B

def OneSide : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Set E) (B : Set T) (b : ℕ),
    3 ≤ b → b * 2^b ≤ B.ncard → (∀ i ∈ B, ProperPart (M i) C) →
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ common, Uniform C M Q common

def BothSides : Prop :=
  ∀ l b : ℕ, 1 ≤ l → 3 ≤ b → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
      (M : Set E → T → Set E),
      A.ncard = 2*l → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, ProperPart (M C i) C) →
      ∃ L ⊆ A, ∃ Q ⊆ B, L.ncard = l ∧ Q.ncard = b ∧
        ∃ common, ∀ C ∈ L, Uniform C (M C) Q common

def TwoMasks : Prop :=
  ∀ {E : Type} (C S T : Set E), ProperPart S C → ProperPart T C →
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (x ∈ S ↔ y ∉ S) ∧ (x ∈ T ↔ y ∉ T)

end GroupOptimization.GeneralDeltaIP.Grid
