import GeneralDeltaChallenges.CrossWalk

/-! # Two possible orientations of the sampled incidences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def spatial (P : Pattern R C S T) (i : R) (j : C) := P.inner.jump i j = 1

def hits (P : Pattern R C S T) (i : R) (j : C) := P.upper i j ≠ P.lower i j

def firstBit (P : Pattern R C S T) (i : R) (j : C) := decide (P.inner.base i j = P.lower i j)

def Read : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
    (∀ b, reading P.inner i j b = P.upper i j ∨ reading P.inner i j b = P.lower i j) ∧
    (spatial P i j → hits P i j ∧ ∀ b,
      reading P.inner i j b = if b = firstBit P i j then P.upper i j else P.lower i j)

def Orientation : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    (∀ i j k, spatial P i j → spatial P i k → firstBit P i j = firstBit P i k) ∧
    (∀ i k j, spatial P i j → spatial P k j → firstBit P i j = firstBit P k j)

def Links : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
    (spatial P i j → walk P (.inl i) (.inr j) ∧ walk P (.inr j) (.inl i)) ∧
    (¬spatial P i j → hits P i j →
      (P.inner.base i j = P.upper i j ∧ before P (.inl i) (.inr j)) ∨
      (P.inner.base i j = P.lower i j ∧ before P (.inr j) (.inl i)))

end GroupOptimization.GeneralDeltaIP.Cross
