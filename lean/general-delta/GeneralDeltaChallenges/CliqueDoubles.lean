import GeneralDeltaChallenges.CliqueWire
import GeneralDeltaChallenges.CliqueStars

/-! # Complete bipartite lists with a doubled matching -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

abbrev Node (n : ℕ) := Fin n × Bool
abbrev Link (n : ℕ) := (Fin n × Fin n) ⊕ Fin n

variable {E M I : Type} {U : Space E} {k n l : ℕ}

def src : Link n → Node n := Sum.elim (fun ij ↦ (ij.1,false)) (fun i ↦ (i,false))
def dst : Link n → Node n := Sum.elim (fun ij ↦ (ij.2,true)) (fun i ↦ (i,true))

def Doubled (U : Space E) (k n : ℕ) :=
  ∃ h : Link n → Bits (Fin k), GraphList U src dst h ∧ ∀ i, h (.inl (i,i)) ≠ h (.inr i)

/-- The two lists differ by a common independent bit. The first list
ranges exactly over the even vectors. -/
def DoubledCycle (U : Space E) (m : ℕ) :=
  ∃ r s : Fin m → E,
    (∀ x ∈ U, (∑ i, x (r i)) = 0 ∧ ∃ t, ∀ i, x (s i) = t + x (r i)) ∧
    ∀ v : Bits (Fin m), ∑ i, v i = 0 → ∀ t : ZMod 2,
      ∃ x ∈ U, ∀ i, x (r i) = v i ∧ x (s i) = t + v i

def DoubleToCycle : Prop :=
  ∀ k m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, 3 ≤ n ∧
    ∀ {E : Type} [Fintype E] (U : Space E), Doubled U k n →
      ∃ P, DoubledCycle (center U P) m

def CycleStar : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (m : ℕ), DoubledCycle U (m+2) →
    ∃ P a x, ∃ (r q : Fin m → E), StarChart (center U P) a x r q

def NoDoubles : Prop :=
  ∀ D k : ℕ, 2 ≤ D → ∃ n : ℕ, 3 ≤ n ∧
    ∀ {E : Type} [Fintype E] (U : Space E), WithCap D U → Doubled U k n → False

end GroupOptimization.GeneralDeltaIP.Clique
