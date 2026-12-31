import GeneralDeltaChallenges.CapPruneLine
import GeneralDeltaChallenges.GridRobust

/-! # Binary patterns tolerant of a bounded change in dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Stable (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U V : Space E),
    distance U V ≤ k → HasMinor U (B n) → HasMinor V (B m)

def TripleStability : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)),
    (∀ m, ∃ n, HasMinor (B n) (triples (B m))) → Stable F B

def StableGrid : Prop := Stable Grid.Edge Grid.gradient

def StableCone : Prop := Stable Cone cone

def Shrink (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ m, ∃ n, Thin (B n) (B m)

def Copies (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ m, ∃ n, HasMinor (B n) (triples (B m))

end GroupOptimization.GeneralDeltaIP.CapPrune
