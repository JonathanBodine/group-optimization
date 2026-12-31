import GeneralDeltaChallenges.FabricPlane
import GeneralDeltaChallenges.MarkStar
import GeneralDeltaChallenges.ShoreDual

/-! # Reading each three-position marker in either orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

/-- The row side reads an even triple directly. On the kernel side the
three pairwise sums are insensitive to a simultaneous toggle. -/
def sensor {e : ℕ} (s : Slot e) (p : Bool) : (Fin e → Bin) →ₗ[Bin] Triple :=
  match s with
  | .empty => 0
  | .single i => LinearMap.pi fun j ↦ if j = 2 then 0 else LinearMap.proj i
  | .triple f => if p then Mark.differences.comp (raw (.triple f)) else raw (.triple f)

def port (S : SignedTree n b k) (p : Bool) (u : Fin b) (j : Fin k) :=
  (sensor (S.slot u j) p).comp (atNode S u)

def Even : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k}, S.Valid → ∀ p u j,
    ∀ y ∈ bag S p u, PortChart.even (sensor (S.slot u j) p y)

def Separate : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}
    {p : Bool} {W : Space n} (v : S.Valid), Owns S home → S.incident u j → shows S p W →
    ∀ x ∈ joined S p, port S p u j x = 0 →
      (↑(shore S home u j) : Set (Fin n)).indicator (x ∘ location v.toPlacement) ∈ W

def WithPort : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} (v : S.Valid) (u : Fin b) (j : Fin k)
    (X : Finset (Fin n)), ∃ W : PortChart.Space (Fin X.card ⊕ Fin 3), Regular W ∧
    ∀ z t, Sum.elim z t ∈ W ↔ ∃ x ∈ joined S false,
      x ∘ location v.toPlacement ∘ X.orderEmbOfFin rfl = z ∧ port S false u j x = t

def Marked : Prop :=
  ∀ {n b k r : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {S : SignedTree n b k}
    {home : Fin n → Fin b}, Model A S → Owns S home →
    ∀ u, Shore.cleanNode (Binary.rowSpace A) S home u

end GroupOptimization.GeneralDeltaIP.Fabric
