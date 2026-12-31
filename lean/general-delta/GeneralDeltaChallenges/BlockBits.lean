import GeneralDeltaChallenges.Block

/-! # Boundary bits and disjoint families of order-one blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

def region (p : ι → C) (T : Finset C) : Set ι := p ⁻¹' (T : Set C)

def Bit (D : Set ι) (f : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) : Prop :=
  ∀ x ∈ U, f x = 0 ↔ restrictCoords (ZMod 2) D x ∈ sectionSpace U D

def label (D : Set ι) (f : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (D ⊕ Unit → ZMod 2) where
  toFun x := Sum.elim (restrictCoords (ZMod 2) D x) (fun _ ↦ f x)
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

def Bad (D : Set ι) : Prop :=
  cutOrder U D = 1 ∧ ∃ f, Bit U D f ∧ ¬ Regular (U.map (label D f))

def Free (p : ι → C) (T : Finset C) : Prop := cutOrder U (region p T) = T.card

def projectionRank (p : ι → C) (T : Finset C) : ℕ :=
  ∑ c ∈ T, finrank (ZMod 2) (project U (fiber p c))

def sectionRank (p : ι → C) (T : Finset C) : ℕ :=
  ∑ c ∈ T, finrank (ZMod 2) (sectionSpace U (fiber p c))

def BitExists : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Set ι),
    cutOrder B D = 1 → ∃ f, Bit B D f

def FreeRanks : Prop :=
  ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C),
    (∀ c ∈ T, cutOrder B (fiber p c) = 1) → Free B p T →
      finrank (ZMod 2) (project B (region p T)) = projectionRank B p T ∧
      finrank (ZMod 2) (sectionSpace B (region p T)) = sectionRank B p T

def Sides (p : ι → C) (H L : Finset C) (q : ℕ) : Prop :=
  finrank (ZMod 2) (project U (region p H)) ≤ sectionRank U p H + q ∧
  projectionRank U p L ≤ finrank (ZMod 2) (sectionSpace U (region p L)) + q

def Select : Prop :=
  ∀ {ι C : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (T : Finset C), (∀ c ∈ T, cutOrder B (fiber p c) = 1) →
    ∃ Y H L : Finset C, Y ⊆ T ∧ Free B p Y ∧ Disjoint H L ∧ H ∪ L = T ∧ Sides B p H L Y.card

end GroupOptimization.GeneralDeltaIP.Block
