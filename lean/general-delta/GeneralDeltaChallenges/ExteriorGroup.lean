import GeneralDeltaChallenges.TransportMinor
import GeneralDeltaChallenges.CyclicTest

/-! # Identifying consecutive vertices by the retained gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def groups (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)) :=
  (∀ j, p (u j) = j ∧ p (after n (u j)) = after m j) ∧
  (∀ i ∉ Set.range u, p i = p (after n i))

def GroupGaps : Prop :=
  ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)), ∃ p, groups u p

def ReadGaps : Prop :=
  ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
    groups u p → ∀ x : Bits (Fin (m+1)), let y := cyclic n (Replication.read (ZMod 2) p x)
    (∀ j, y (u j) = cyclic m x j) ∧ ∀ i ∉ Set.range u, y i = 0

def ReadTable : Prop :=
  ∀ {m n : ℕ} (u : Fin (m+1) ↪o Fin (n+1)) (p : Fin (n+1) → Fin (m+1)),
    groups u p → ∀ (x : Bits (Fin (m+1))) (z : Bits (Fin (n+1))),
      z ⬝ᵥ cyclic n (Replication.read (ZMod 2) p x) = CyclicTest.readCols u z ⬝ᵥ cyclic m x

end GroupOptimization.GeneralDeltaIP.Exterior
