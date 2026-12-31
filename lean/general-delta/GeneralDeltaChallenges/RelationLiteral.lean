import GeneralDeltaChallenges.RelationReduced

/-! # Physical evaluations on grouped sections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type}

def proper (g : M → I) (i : I) (F : Set M) :=
  F.Nonempty ∧ F ⊂ fiber g i

def Swaps (L : Rel E M) (a b : M) (x : Bits (E ⊕ M)) :=
  x ∈ L ∧ marks E M x = pair a b

def Detects (L : Rel E M) (d : E) (a b : M) :=
  ∃ x, Swaps L a b x ∧ x (.inl d) ≠ 0

variable [Fintype M]

def Pure (L : Rel E M) (g : M → I) (d : E) :=
  ∀ x ∈ L, codeMap E g x = 0 → x (.inl d) = 0

def Reads (L : Rel E M) (d : E) (F : Set M) :=
  ∀ x ∈ L, x (.inl d) = parity F (marks E M x)

def Literal (L : Rel E M) (g : M → I) (d : E) (i : I) (F : Set M) :=
  proper g i F ∧ Reads L d F

def OneGroup : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E)
    (a b u v : M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    g a = g b → g u = g v → Detects L d a b → Detects L d u v → g a = g u

def TestRep : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E)
    (f : I → M) (a : M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    Reps L g f → Detects L d a (f (g a)) →
    (∀ x ∈ restricted L (Set.range f), x (.inl d) = 0) ∨
    (∀ x ∈ restricted L (Set.range f), x (.inl d) = codeMap E g x (g a))

def ReadLaws : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d : E),
    EvenMarks T → Maximum T s r → Grouped T L s r g C → active L = Set.univ →
    Pure L g d ∨ ∃ i F, Literal L g d i F

def Nested : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (d e : E)
    (i : I) (F G : Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Literal L g d i F → Literal L g e i G →
    F ⊆ G ∨ G ⊆ F ∨ Disjoint F G

end GroupOptimization.GeneralDeltaIP.Relations
