import GeneralDeltaChallenges.RelationFresh

/-! # Reduction to a section using every marked coordinate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M : Type}

def Faithful (T : Rel E M) := Set.InjOn (phys E M) (T : Set (Bits (E ⊕ M)))

def Repaired (T : Rel E M) (k : ℕ) : Prop :=
  ∃ W, T ≤ W ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) T + k ∧ PairGen W

def FullEnlarge : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Faithful T →
    Maximum T s r → 0 < s → Grouped T L s r g C → active L = Set.univ →
    Repaired T (3*r)

def ActiveEnlarge : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), EvenMarks T → Faithful T →
    Maximum T s r → 0 < s → Grouped T L s r g C → active L = active T →
    Repaired T (3*r)

def FaithfulEnlarge : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) (s r : ℕ),
    EvenMarks T → Faithful T → Maximum T s r → Repaired T (3*r)

def DropInactive : Prop := FullEnlarge → ActiveEnlarge

def AddCopies : Prop := FaithfulEnlarge → Enlarge

def SplitOff : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I), Grouped T L s r g C →
    ∀ H : Set (E ⊕ M), Disjoint H (live L) →
    (∀ y ∈ T, H.indicator y ∈ T) →
    (∀ x, Pair.Elementary T x → support x ⊆ H → wt (marks E M x) ≤ 2) →
    ∀ k, Repaired (center T H) k → Repaired T k

end GroupOptimization.GeneralDeltaIP.Relations
