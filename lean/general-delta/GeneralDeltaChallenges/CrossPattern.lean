import GeneralDeltaChallenges.SampleMoves
import GeneralDeltaChallenges.TimedBand

/-! # Internal readings and cross readings of a homogeneous ordered sample -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Pattern (R C S T : Type) where
  inner : Data R C S T
  upper : R → Bits C
  lower : R → Bits C

def outer (P : Pattern R C S T) : Data R C S T :=
  ⟨P.upper,P.upper + P.lower,P.inner.out,P.inner.feed⟩

def sample (P : Pattern R C S T) (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ) :
    Band I J S T :=
  ⟨table P.inner p q x y,fun i j ↦ P.upper (p i) (q j),fun i j ↦ P.lower (p i) (q j)⟩

def consistent (P : Pattern R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    enough (sample P p q x y)

def ordered (P : Pattern R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    ∃ (u : I → ℤ) (v : J → ℤ),
    ∀ i j, let a := (table P.inner p q x y).entry i j
           (a ≠ P.upper (p i) (q j) → v j < u i) ∧
           (a ≠ P.lower (p i) (q j) → u i < v j)

def Admissible : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), consistent P → admissible (outer P)

def Order : Prop :=
  ∀ {R C S T : Type} (P : Pattern R C S T), consistent P → ordered P

end GroupOptimization.GeneralDeltaIP.Cross
