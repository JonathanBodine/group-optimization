import GeneralDeltaChallenges.RelationLiteral

/-! # Transferring a proper subset between groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def transfer (g : M → I) (F : Set M) (j : I) (a : M) := if a ∈ F then j else g a

def pivot (L : Rel E M) (y : Bits (E ⊕ M)) (d : E) :=
  center (bump L y) {Sum.inl d}

def rest (L : Rel E M) := {d : E | ∀ x ∈ L, x (.inl d) = 0}

variable [Fintype M]

def residual (d : E) (F : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (.inl d) + (parity F).comp (marks E M)

def pureSet (L : Rel E M) (g : M → I) := {d | Pure L g d ∧ d ∉ rest L}

def Partner : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
    (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
    ∃ x ∈ pivot L y d, x ∉ L ∧ ∃ a ∈ F, ∃ b ∉ F, marks E M x = pair a b

def Regroup : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
    (i : I) (F : Set M), Grouped T L s r g C → active L = Set.univ →
    OneMore T L y → Literal L g d i F → residual d F y = 1 →
    ∀ x ∈ pivot L y d, x ∉ L → ∀ a ∈ F, ∀ b ∉ F, marks E M x = pair a b →
      Grouped T (pivot L y d) s r (transfer g F (g b)) C ∧
      active (pivot L y d) = Set.univ

def Exchange : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
    (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
    ∃ j, Grouped T (pivot L y d) s r (transfer g F j) C ∧
      active (pivot L y d) = Set.univ

end GroupOptimization.GeneralDeltaIP.Relations
