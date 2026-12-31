import GeneralDeltaChallenges.RelationExchange

/-! # Tracking literal readings through a transfer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def divides (g : M → I) (F : Set M) (i : I) :=
  ∃ a ∈ F, ∃ b ∉ F, g a = i ∧ g b = i

def thin (g : M → I) (F : Set M) := ∀ i j, divides g F i → divides g F j → i = j

def changeSet (G F : Set M) (t : ZMod 2) := if t = 0 then G else symmDiff G F

def Typed (L : Rel E M) [Fintype M] (g : M → I) (d : E) (F : Set M) :=
  Reads L d F ∧ (F = ∅ ∨ ∃ i, proper g i F)

def ThinTransfer : Prop :=
  ∀ {M I : Type} (g : M → I) (i j k : I) (F G : Set M) (t : ZMod 2),
    Surjective g → proper g i F → proper g k G → (F ⊆ G ∨ G ⊆ F ∨ Disjoint F G) →
    G ≠ fiber g i \ F → thin (transfer g F j) (changeSet G F t) →
    changeSet G F t = ∅ ∨ ∃ l, proper (transfer g F j) l (changeSet G F t)

def Unique : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E) (F G : Set M),
    Grouped T L s r g C → active L = Set.univ → Typed L g d F → Typed L g d G → F = G

def Update : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
    (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
    ∀ j, Grouped T (pivot L y d) s r (transfer g F j) C →
    active (pivot L y d) = Set.univ →
    ∀ e G, Typed L g e G → G ≠ fiber g i \ F →
      Typed (pivot L y d) (transfer g F j) e (changeSet G F (residual e G y))

def NoTriple : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (y : Bits (E ⊕ M)) (d : E)
    (i : I) (F : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → OneMore T L y → Literal L g d i F → residual d F y = 1 →
    ∀ (e u : E) (k : I) (G : Set M), i ≠ k → Literal L g e i (fiber g i \ F) →
    Literal L g u k G → residual e (fiber g i \ F) y = 1 → residual u G y = 0

end GroupOptimization.GeneralDeltaIP.Relations
