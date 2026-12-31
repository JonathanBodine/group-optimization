import GeneralDeltaChallenges.TerminalAmbient

/-! # Strict neighborhood inequalities for parity cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

def hood (N : V → Set V) (X : Set V) : Set V := {y | ∃ x ∈ X, y ∈ N x}

def Slack (U : Set V) (N : V → Set V) :=
  ∀ X ⊆ U, X.Nonempty → X.ncard + 1 ≤ (hood N X).ncard

def Thin (U : Set V) (N L : V → Set V) :=
  (∀ u ∈ U, L u ⊆ N u) ∧ Slack U L

def CutArc (N : V → Set V) (u v : V) (x : V) := if x = u then N x \ {v} else N x

def shift (u v : V) (x : V) := if x = u then v else x

def Fuse (N : V → Set V) (u v : V) (x : V) :=
  shift u v '' (if x = v then N x ∪ N u else N x)

def Prune : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), Slack U N →
    ∃ L, Thin U N L ∧ ∀ u ∈ U, (L u).ncard = 2

def Leaf : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V), Slack U N → U.Nonempty →
    (∀ u ∈ U, (N u).ncard = 2) →
    ∃ u ∈ U, ∃ v ∈ N u, ∀ x ∈ U, v ∈ N x → x = u

def CutFuse : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (u v : V),
    Slack U N → u ∈ U → u ∈ N u → v ∈ N u → u ≠ v →
      Slack U (CutArc N u v) ∨ Slack (U \ {u}) (Fuse N u v)

end GroupOptimization.GeneralDeltaIP.Terminal
