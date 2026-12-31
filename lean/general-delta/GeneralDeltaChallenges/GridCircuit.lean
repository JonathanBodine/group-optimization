import GeneralDeltaChallenges.GridCocut

/-! # Circuits, small cuts and one-label interfaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- A minimal dependent set of coordinate forms. -/
structure Circuit (U : Space E) (C : Set E) : Prop where
  dep : rk U C < C.ncard
  minimal : ∀ S, S ⊂ C → rk U S = S.ncard

def CircuitDual : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (C : Set E),
    Circuit U C ↔ Cocut (dual U) Set.univ C

def SelectCircuit : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ C : Set E, Circuit U C ∧ e ∉ C ∧ nullity U (insert e C) ≤ 2 ∧
        k * overlap U (insert e C) (insert e C)ᶜ ≤ nullity U Set.univ

def SparseSuffix : Prop :=
  ∀ n a : ℕ, 4 ≤ n → ∃ k : ℕ, 2 ≤ k ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E), OmitBoth n U →
      4 * (a+1) ≤ nullity U Set.univ → nullity U A ≤ 2 →
      k * overlap U A Aᶜ ≤ nullity U Set.univ →
      ∃ B : Set E, Disjoint A B ∧ a ≤ nullity U B ∧ overlap U A B ≤ 1

/-- Replacing a part by a single marked label, seen from the other part. -/
structure Compresses (U V : Space E) (A B : Set E) (f : E) : Prop where
  mark : f ∈ A
  keep : ∀ X ⊆ B, rk V X = rk U X
  read : ∀ X ⊆ B, ∀ Y ⊆ B, overlap V X (insert f Y) = overlap U X (A ∪ Y)
  off : ∀ C, Circuit V C → f ∉ C → C ⊆ B

def CompressMark : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (A B : Set E),
    OmitBoth n U → A.Nonempty → Disjoint A B → overlap U A B ≤ 1 →
    ∃ V : Space E, ∃ f : E, OmitBoth n V ∧ Compresses U V A B f ∧
      nullity U B ≤ nullity V Set.univ

end GroupOptimization.GeneralDeltaIP.Grid
