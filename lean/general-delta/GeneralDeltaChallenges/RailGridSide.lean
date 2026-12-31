import GeneralDeltaChallenges.Arcs

/-! # Contracting an interval on a side of the grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def openSpan (a b : Rim n) := rimCell '' Set.Ioo (min a b) (max a b)
def closedSpan (a b : Rim n) := rimCell '' Set.Icc (min a b) (max a b)

def cable (a b : Rim n) (S : Set (Vertex n)) :=
  NextTo (insert (rimCell (min a b)) S) (rimCell (min a b)) (rimCell (max a b))

def SideLink : Prop :=
  ∀ {n : ℕ} {a b : Rim n}, a ≠ b → side a = side b → cable a b (openSpan a b)

def SidePin : Prop :=
  ∀ {n : ℕ} {a b : Rim n}, side a = side b →
    ∀ x, flat (closedSpan a b) x → x (rimCell a) = x (rimCell b)

def BetweenSlots : Prop :=
  ∀ {n h : ℕ} {a b c : Rim n}, side a = side b → safe h a → safe h b →
    c ∈ Set.Icc (min a b) (max a b) → safe h c

def SafeInj : Prop :=
  ∀ {n : ℕ} {a b : Rim n}, safe 1 a → rimCell a = rimCell b → a = b

end GroupOptimization.GeneralDeltaIP.RailGrid
