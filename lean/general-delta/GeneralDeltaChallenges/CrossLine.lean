import GeneralDeltaChallenges.CrossLinks

/-! # An induced path in the cross readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def line (A : Data R C S T) (u : ℤ → R) (v : ℤ → C) :=
  ∀ a b, A.jump (u a) (v b) = 1 ↔ a = b ∨ a = b+1

def tied (P : Pattern R C S T) (i j : Vertex R C) := walk P i j ∧ walk P j i

def LineWalk : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    ∀ u v, line P.inner u v →
    ∀ a b, tied P (.inl (u a)) (.inl (u b)) ∧ tied P (.inl (u a)) (.inr (v b))

def Induced : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    ∀ u v, line P.inner u v → line (outer P) u v

def FirstAlong : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
    ∀ u v, line P.inner u v →
    ∃ b : Bool, ∀ a c, (a = c ∨ a = c+1) → firstBit P (u a) (v c) = b

end GroupOptimization.GeneralDeltaIP.Cross
