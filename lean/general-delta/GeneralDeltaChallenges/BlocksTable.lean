import GeneralDeltaChallenges.BlocksBands

/-! # An array of blocks and the vertical approach columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Blocks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle LiftGrid

variable {E V : Type} {G : Scene E V} {o : V} {P Q : ℕ → ℕ → Set V}
  {h n m k r i j l w x y u v : ℕ} {L A B X Y S T : Set V}

def base (k l : ℕ) := k+l+1

def pos (b w i : ℕ) := b + (w+5)*i

def last (b w i : ℕ) := pos b w i + w+4

def length (n k w : ℕ) :=
  last (base k (3*(n+1))) w n + 3*(n+1)+1

structure Table (G : Scene E V) (o : V) (P Q : ℕ → ℕ → Set V) (r b w n : ℕ) : Prop where
  tile : ∀ i j, i ≤ n → j ≤ n → Tile G o P r
    (pos b w i) (pos b w j) (last b w i) (last b w j) (Q i j)

def TableExists : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ n b, 0 < b → last b w n < r →
    ∃ Q, Table G o P Q r b w n

def TableLayout : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {n b} {Q}, Table G o P Q r b w n →
    Layout G.a G.b (Torso.ordinary G o) Q n

def Approaches : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {n b} {Q}, 0 < b → Table G o P Q r b w n →
    Layout G.a G.b (Torso.ordinary G o) Q n → ∀ k,
    ∃ (t : Fin (n+1) → V) (D : Fin (n+1) → Set V),
      Fences.Arrivals G.a G.b (Torso.ordinary G o) (low L P r k) (area Q n) t D ∧
        ∀ i, t i ∈ Q i.val 0

def Setup : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {L : Set V} {P : ℕ → ℕ → Set V} {r w : ℕ},
    Ground G o L P r w → ∀ {n k}, k ≤ n → length n k w ≤ r →
    ∃ Q, Fences.Setup G o (low L P r k) (guard P r k) Q n k

end GroupOptimization.GeneralDeltaIP.Blocks
