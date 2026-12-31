import GeneralDeltaChallenges.FabricPort

/-! # Restrictions imposed on the central bag by the other nodes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def dead (S : SignedTree n b k) (p : Bool) (u : Fin b) (j : Fin k) (i : Fin 3) :=
  ∀ x ∈ joined S p, port S p u j x i = 0

def LiftCycle : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, BinaryTree S → ∀ u,
    ∀ y ∈ bag S true u, ∃ x ∈ joined S true, atNode S u x = y

def Paste : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u,
    ∀ y ∈ bag S p u, (∀ j, S.incident u j →
      ∃ x ∈ joined S p, endWord S u j x = raw (S.slot u j) y) →
    ∃ x ∈ joined S p, atNode S u x = y

def ExtendLocal : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → BinaryTree S → ∀ p u,
    ∀ y ∈ bag S p u, (∀ j, S.incident u j → ∀ i, dead S p u j i →
      sensor (S.slot u j) p y i = 0) →
    ∃ x ∈ joined S p, atNode S u x = y

end GroupOptimization.GeneralDeltaIP.Fabric
