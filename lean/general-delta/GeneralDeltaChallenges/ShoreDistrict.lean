import GeneralDeltaChallenges.ShoreRefine
import GeneralDeltaChallenges.DisplayProduct

/-! # The partition around a vertex of the decomposition tree -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

def region (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) (i : Fin n) : Set (Fin n) :=
  {j | ∃ e, S.incident u e ∧ i ∈ shore S home u e ∧ j ∈ shore S home u e} ∪ {i}

def district (S : SignedTree n b k) (home : Fin n → Fin b) (u : Fin b) : Family n :=
  fun i ↦ if ∀ j ∈ region S home u i, i ≤ j then univ.filter (· ∈ region S home u i) else ∅

def Districts : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} (home : Fin n → Fin b) (u : Fin b), S.Valid →
    Partition (district S home u) ∧ ∀ i, district S home u i = ∅ ∨
      (home i = u ∧ district S home u i = {i}) ∨
      ∃ j, S.incident u j ∧ district S home u i = shore S home u j

def DistrictCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n b k : Ω → ℕ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}
    {u : ∀ i, Fin (b i)}, (∀ i, Owns (S i) (home i)) →
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ (S i).encode) →
    SP E (fun i ↦ .idx (u i).val) →
    SP E (fun i ↦ masks (district (S i) (home i) (u i)))

def Small : Prop :=
  ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)), X.card ≤ 1 →
    block (segment L X true) (segment L X false)

end GroupOptimization.GeneralDeltaIP.Shore
