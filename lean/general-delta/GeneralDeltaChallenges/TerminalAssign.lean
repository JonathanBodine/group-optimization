import GeneralDeltaChallenges.TerminalSlack

/-! # Assigning parity bits under a strict neighborhood inequality -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}

/-- Each remaining nonterminal contributes one bit to a choice of two neighbors. -/
def AssignOdd : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (z : Bits V),
    Slack U N → (∀ u ∈ U, (N u).ncard = 2) →
    ∃ g : V → V, (∀ u ∈ U, g u ∈ N u) ∧
      U.ncard ≤ (hood N U ∩ support (z + collapse g (U.indicator (fun _ ↦ 1)))).ncard

structure Board (U T J : Set V) (N : V → Set V) (z : Bits V) : Prop where
  apart : Disjoint U T
  marks : J ⊆ support z
  bits : support z ⊆ U ∪ T
  targets : ∀ u ∈ U, N u ⊆ (U ∪ T) \ J
  loops : ∀ u ∈ U, u ∉ J → u ∈ N u
  slack : Slack U N

/-- Every source can be joined to its chosen terminal using only
arcs inside the fibers of the assignment. -/
def Bonds (U : Set V) (N : V → Set V) (g : V → V) : Space V :=
  lin {z | ∃ u ∈ U, ∃ v ∈ N u, g u = g v ∧ z = pair u v}

structure Placed [Fintype V] (U T J : Set V) (N : V → Set V) (z : Bits V) (g : V → V) :
    Prop where
  fixes : ∀ v ∈ T, g v = v
  sends : ∀ u ∈ U, g u ∈ T
  paths : ∀ u ∈ U, pair u (g u) ∈ Bonds U N g
  odd : J.ncard ≤ wt (collapse g z)

def LastAssign : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V),
    Board U T J N z → U ⊆ J → ∃ g, Placed U T J N z g

def ParityCells : Prop :=
  ∀ {V : Type} [Fintype V] (U : Set V) (N : V → Set V) (T J : Set V) (z : Bits V),
    Board U T J N z → ∃ g, Placed U T J N z g

end GroupOptimization.GeneralDeltaIP.Terminal
