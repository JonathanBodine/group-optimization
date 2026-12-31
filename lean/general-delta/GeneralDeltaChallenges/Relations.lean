import GeneralDeltaChallenges.Pair
import GeneralDeltaChallenges.Block

/-! # Binary relations with physical and marked coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

abbrev Bits (I : Type) := I → ZMod 2
abbrev Space (I : Type) := Submodule (ZMod 2) (Bits I)
abbrev Rel (E M : Type) := Space (E ⊕ M)

def marks (E M : Type) := Replication.read (ZMod 2) (Sum.inr : M → E ⊕ M)
def phys (E M : Type) := Replication.read (ZMod 2) (Sum.inl : E → E ⊕ M)

def wt (x : Bits I) := (support x).ncard

def live (U : Space I) := {i | ∃ x ∈ U, x i ≠ 0}

def active (T : Rel E M) := {i | ∃ x ∈ T, x (.inr i) ≠ 0}

def light (U : Space M) := {x | x ∈ U ∧ wt x ≤ 2}

def Generated (U : Space M) := U ≤ Submodule.span (ZMod 2) (light U)

def attainable (T : Rel E M) (D : Set E) :=
  (center T (Sum.inl '' D)).map (marks E M)

def PairGen (T : Rel E M) := ∀ D, Generated (attainable T D)

def EvenMarks [Fintype M] (T : Rel E M) := ∀ x ∈ T, ∑ i, x (.inr i) = 0

def Clean (L : Rel E M) := ∀ x ∈ L, x ≠ 0 → 4 ≤ wt (marks E M x)

def Section (U L : Space I) := ∃ S, L = center U S

def Maximum (T : Rel E M) (s r : ℕ) :=
  (∃ L, Section T L ∧ Clean L ∧ finrank (ZMod 2) L = s ∧ (active L).ncard = r) ∧
  ∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ s ∧
    (finrank (ZMod 2) L = s → (active L).ncard ≤ r)

def PairCriterion : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M),
    PairGen T ↔ ∀ x, Pair.Elementary T x → wt (marks E M x) ≤ 2

def PinOutputs : Prop :=
  ∀ {M : Type} [Fintype M] (U : Space M) (S : Set M),
    Generated U → Generated (center U S)

def Enlarge : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ),
    EvenMarks T → Maximum T s r →
    ∃ W, T ≤ W ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) T + 3*r ∧ PairGen W

end GroupOptimization.GeneralDeltaIP.Relations
