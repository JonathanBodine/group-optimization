import GeneralDeltaChallenges.Fabric

/-! # Regularity before dropping the virtual columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def Cycles : Prop :=
  ∀ {e : ℕ} (D : Display e) (x : Fin e → Bin), x ∈ cycles D ↔ Kernel D x

def LocalRegular : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u, Regular (bag S p u)

def Independent : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {p : Bool},
    (∀ u, Regular (bag S p u)) → Regular (allBags S p)

def Triangle : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
    ∀ (u : Fin b) (j : Fin k) (f : Fin 3 → Fin (S.cols u)),
      S.slot u j = .triple f → ∀ w ∈ bag S false u, PortChart.even (w ∘ f)

def Extend : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {J : Finset (Fin k)} (j : Fin k),
    S.Valid → j ∉ J → Regular (lanes S false J) → Regular (lanes S false (insert j J))

def Forest : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid →
    ∀ J : Finset (Fin k), Regular (lanes S false J)

end GroupOptimization.GeneralDeltaIP.Fabric
