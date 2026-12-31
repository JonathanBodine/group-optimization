import GeneralDeltaChallenges.JumpPath

/-! # Finite tables with prescribed times -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

/-- The base value is read when the row precedes the column. Ties are
broken by putting columns first. -/
structure Data (R C S T : Type) where
  base : R → Bits C
  jump : R → Bits C
  out : R → Bits S
  feed : C → Bits T

def reading (P : Data R C S T) (i : R) (j : C) (b : Bool) :=
  if b then P.base i j + P.jump i j else P.base i j

def table (P : Data R C S T) (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ) :
    Chart I J S T :=
  ⟨fun i j ↦ reading P (p i) (q j) (decide (y j ≤ x i)), P.out ∘ p,P.feed ∘ q⟩

def admissible (P : Data R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    valid (table P p q x y)

def path (P : Data (Fin (d+1)) (Fin d) S T) :=
  ∀ i j, P.jump i j = if i = j.castSucc ∨ i = j.succ then 1 else 0

def PathBound : Prop :=
  ∀ h : ℕ, ∃ r : ℕ, ∀ {d : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (P : Data (Fin (d+1)) (Fin d) S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → path P → admissible P → d ≤ r

def Pullback : Prop :=
  ∀ {R C S T I J : Type} (A : Chart R C S T) (p : I → R) (q : J → C),
    valid A → valid (pick A p q)

def reversed (P : Data R C S T) : Data C R T S :=
  ⟨fun j i ↦ P.base i j,fun j i ↦ P.jump i j,P.feed,P.out⟩

def Reverse : Prop :=
  ∀ {R C S T : Type} (P : Data R C S T), admissible P → admissible (reversed P)

def sub (P : Data R C S T) (p : I → R) (q : J → C) : Data I J S T :=
  ⟨fun i j ↦ P.base (p i) (q j),fun i j ↦ P.jump (p i) (q j),P.out ∘ p,P.feed ∘ q⟩

def Restrict : Prop :=
  ∀ {R C S T I J : Type} (P : Data R C S T) (p : I → R) (q : J → C),
    admissible P → admissible (sub P p q)

end GroupOptimization.GeneralDeltaIP.Timed
