import GeneralDeltaChallenges.ShoreDistrict

/-! # Private components before choosing the orientation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def TaggedDual : Prop :=
  ∀ {E : Type} [Fintype E] (U V : PortChart.Space E),
    PortChart.tagged U V → PortChart.tagged (dual V) (dual U)

def PromisingDual : Prop :=
  ∀ {n : ℕ} {S : Family n} (L : Rational n), Promising L S → Promising (dual L) S

def marked (W : Space n) (X : Finset (Fin n)) :=
  PortChart.tagged (segment W X true) (segment W X false)

def cleanNode (W : Space n) (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) :=
  ∀ j, S.incident u j → marked W (shore S home u j)

def Supply : Prop :=
  ∀ {n b k : ℕ} {L : Rational n} {W : Space n} {S : SignedTree n b k}
    {home : Fin n → Fin b} {u : Fin b}, S.Valid →
    DisplayTree.ready L W S home u → cleanNode W S home u →
      Partition (district S home u) ∧ Promising L (district S home u)

end GroupOptimization.GeneralDeltaIP.Shore
