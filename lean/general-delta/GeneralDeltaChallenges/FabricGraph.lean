import GeneralDeltaChallenges.FabricPins

/-! # Graph readings at the central node -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def edge {V : Type} (f : (V → Bin) → Bin) : Prop :=
  ∃ a z, ∀ x, f x = x z - x a

structure Network (S : SignedTree n b k) (p : Bool) (u : Fin b)
    (V : Type) [Fintype V] [Nonempty V] (g : (V → Bin) → Local S u) : Prop where
  covers : ∀ y, y ∈ bag S p u ↔ ∃ x, g x = y
  entry : ∀ a, edge fun x ↦ g x a
  port : ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i

def network (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : (V → Bin) → Local S u), Network S p u V g

def low (S : SignedTree n b k) (u : Fin b) := finrank Bin (bag S false u) ≤ 5

def Cases : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ u,
    network S false u ∨ network S true u ∨ low S u

def Contract : Prop :=
  ∀ {V E : Type} [Fintype V] [Nonempty V] (g : E → (V → Bin) → Bin),
    (∀ i, edge (g i)) →
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (q : V → Y),
      ∀ x, (∀ i, g i x = 0) ↔ ∃ y, x = y ∘ q

def visible (S : SignedTree n b k) (p : Bool) (u : Fin b) :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (g : (V → Bin) → Local S u),
    (∀ y, (∃ w ∈ joined S p, atNode S u w = y) ↔ ∃ x, g x = y) ∧
    (∀ a, edge fun x ↦ g x a) ∧
    ∀ j i, edge fun x ↦ sensor (S.slot u j) p (g x) i

def Visible : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {p : Bool} {u : Fin b}, S.Valid → BinaryTree S →
    network S p u → visible S p u

end GroupOptimization.GeneralDeltaIP.Fabric
