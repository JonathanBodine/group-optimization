import GeneralDeltaChallenges.AstraWalksChains
import GeneralDeltaChallenges.Paper3Layout

/-! # The position graph and capacity of every split of a track -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


def Active (L : Tracks) (i : ℕ) := ∃ X ∈ L, i ∈ X

def Step (L : Tracks) (i j : ℕ) :=
  (i+1 = j ∨ j+1 = i) ∧ ∃ X ∈ L, i ∈ X ∧ j ∈ X

def Net (T : Tour f S) (L : Tracks) : ℕ ⊕ V → ℕ ⊕ V → Prop
  | .inl i, .inl j => Step L i j
  | .inl i, .inr v => Active L i ∧ (T.x i).1 = v
  | .inr v, .inl j => Active L j ∧ (T.x j).1 = v
  | .inr _, .inr _ => False

def before (V : Type) (X : Finset ℕ) (z : ℕ) : Set (ℕ ⊕ V) :=
  {p | ∃ i ∈ X, i < z ∧ p = Sum.inl i}
def after (V : Type) (X : Finset ℕ) (z : ℕ) : Set (ℕ ⊕ V) :=
  {p | ∃ i ∈ X, z ≤ i ∧ p = Sum.inl i}

def pathBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 2^(k+1) * (1+pathBound c k)^(k+1) * (k+2)^(k+2) * c

/-- Positions not on the selected tracks are isolated. Non-occurring
physical vertices are also isolated. Neither changes a path packing. -/
def LinkageBound : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (L : Tracks) (c : ℕ),
    T.Orderly L → T.FewReturns L c →
    ∀ M ⊆ L, ∀ X ∈ M, ∀ z,
      TrackNet.capacity (T.Net M) (before V X z) (after V X z) (pathBound c M.card)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
