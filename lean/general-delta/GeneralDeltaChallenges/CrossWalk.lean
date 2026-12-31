import GeneralDeltaChallenges.CrossPattern

/-! # Forced comparisons and directed walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

abbrev Vertex (R C : Type) := R ⊕ C

def arc (P : Pattern R C S T) : Vertex R C → Vertex R C → ℤ → ℤ → Prop
  | .inl i, .inr j, a, b => reading P.inner i j (decide (b ≤ a)) ≠ P.lower i j
  | .inr j, .inl i, b, a => reading P.inner i j (decide (b ≤ a)) ≠ P.upper i j
  | _, _, _, _ => False

def step (P : Pattern R C S T) (i j : Vertex R C) := ∀ a, ∃ b, arc P i j a b

def fixedArc (P : Pattern R C S T) (i j : Vertex R C) := ∀ a b, arc P i j a b

abbrev walk (P : Pattern R C S T) := Relation.ReflTransGen (step P)

def before (P : Pattern R C S T) (i j : Vertex R C) :=
  ∃ a b, walk P i a ∧ fixedArc P a b ∧ walk P b j

def timedArc (P : Pattern R C S T) (i j : Vertex R C × ℤ) := arc P i.1 j.1 i.2 j.2

def NoTimedCycle : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    ∀ v, ¬Relation.TransGen (timedArc P) v v

def NoReturn : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    ∀ i j, fixedArc P i j → ¬walk P j i

def Before : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    (∀ i, ¬before P i i) ∧ (∀ i j, before P i j → walk P i j) ∧
    (∀ i j k, walk P i j → before P j k → before P i k) ∧
    (∀ i j k, before P i j → walk P j k → before P i k) ∧
    (∀ i j k, before P i j → before P j k → before P i k)

end GroupOptimization.GeneralDeltaIP.Cross
