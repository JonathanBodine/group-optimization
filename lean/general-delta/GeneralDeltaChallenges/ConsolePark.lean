import GeneralDeltaChallenges.ConsoleRoad

/-! # Parking other signals outside the exchange interval -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def exchanged (l r i j u v : Fin n) : Test n := fun a b ↦
  b u = a j ∧ b v = a i ∧ ∀ t, t < l ∨ r < t → b t = a t

def occupied (l r i j : Fin n) := l ≤ i ∧ i < j ∧ j ≤ r

def room (k : ℕ) (l r : Fin n) := k ≤ l.val ∧ r.val + k < n

def Placement : Prop :=
  ∀ {n k : ℕ} (l r i j : Fin n), room k l r → occupied l r i j →
    ∀ (m : ℕ), m ≤ k → ∀ a b : Fin m, a.val + 1 = b.val →
    ∃ p : Fin m → Fin n, StrictMono p ∧ p a = i ∧ p b = j ∧
      ∀ t, t ≠ a → t ≠ b → p t < l ∨ r < p t

def Park : Prop :=
  ∀ {n k : ℕ} (U : Kit n) (l r i j u v : Fin n), room k l r →
    occupied l r i j → occupied l r u v → U.moves (exchanged l r i j u v) → swaps U k

def NoSwap : Prop :=
  ∀ (S T : Type) [Fintype S] [Fintype T], ∃ k : ℕ,
    ∀ {n : ℕ} {E C : Type} [Fintype E] (P : Board n E C S T) (q : Fin n → C),
    admissible P → path (road P q) → ∀ l r i j u v,
      room k l r → occupied l r i j → occupied l r u v →
      ¬moves P (start P q) (exchanged l r i j u v)

end GroupOptimization.GeneralDeltaIP.Console
