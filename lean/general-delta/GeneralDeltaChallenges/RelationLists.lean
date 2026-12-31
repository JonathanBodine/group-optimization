import GeneralDeltaChallenges.RelationTests
import GeneralDeltaChallenges.RelationBlocks
import GeneralDeltaChallenges.RelationSignals

/-! # Lists indexed by distinct proper readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M : Type}

def listMap (P : E → Set M) (D : Set E) (d : D) : ↥(P '' D) :=
  ⟨P d,Set.mem_image_of_mem P d.property⟩

def listed [Fintype M] (P : E → Set M) (D : Set E) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits D :=
  LinearMap.pi fun d ↦ residual d.val (P d)

def Partitions : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Paired g D P → Blocks (Subtype.val : ↥(P '' D) → Set M) ∧
      Even (P '' D).ncard ∧ (4 ≤ (P '' D).ncard → ∀ y, OneMore T L y →
        ¬ ∀ d ∈ D, residual d (P d) y = 1)

def ListedTests : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Smaller T s r C D.ncard → Blocks (Subtype.val : ↥(P '' D) → Set M) →
    Even (P '' D).ncard → ¬Generated (tests T D Z P) →
      4 ≤ (P '' D).ncard ∧ ∃ y, OneMore T L y ∧ ∀ d ∈ D, residual d (P d) y = 1

end GroupOptimization.GeneralDeltaIP.Relations
