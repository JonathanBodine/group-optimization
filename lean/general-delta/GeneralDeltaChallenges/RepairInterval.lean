import GeneralDeltaChallenges.RepairCount
import GeneralDeltaChallenges.RepairLift

/-! # Thresholds for removing a long elementary word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def cutoff (n : ℕ) : ℕ → ℕ
  | 0 => 4*n+4
  | k+1 => cutoff n k * (2^markRank n + 4) + 2*n

def longBound (n : ℕ) := cutoff n n

def ExactRank : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ),
    (∃ V, Section U V ∧ Three V O ∧ n ≤ finrank (ZMod 2) V) → rankAt U O 0 n

def ElementaryLine : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (m : ℕ), 2 ≤ m →
    ∀ x, Pair.Elementary U x → m < size O x → rankAt U O m 1

def FlatInterval : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ), Limit U O n →
    rankAt U O (longBound n) 1 →
    ∃ m t s, 2*n+2 ≤ m ∧ 3*m ≤ t ∧ m * 2^markRank n + 2*n ≤ t ∧
      0 < s ∧ s ≤ n ∧ RankLimit U O m s ∧ RankLimit U O t s

def ShortOnFlat : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (m s : ℕ),
    2*s+2 ≤ m → RankLimit U O m s →
    finrank (ZMod 2) (center U K) = s → Large (center U K) O m → ShortReps U O K m

def SmallActive : Prop :=
  ∀ {I : Type} [Fintype I] (W : Space I) (O : Set I) (m r : ℕ),
    finrank (ZMod 2) (project W O) ≤ r →
    (∀ i ∈ live W ∩ O, ∃ x ∈ W, x i ≠ 0 ∧ size O x ≤ m) →
    (live W ∩ O).ncard ≤ m * 2^r

def SmallOnPins : Prop :=
  ∀ {I : Type} [Fintype I] (V : Space I) (O K H : Set I) (m : ℕ),
    sees V K → H ⊆ K → (∀ x, Atom V K x → size O x ≤ m) →
    ∀ i ∈ live (center V H) ∩ O, ∃ x ∈ center V H, x i ≠ 0 ∧ size O x ≤ m

end GroupOptimization.GeneralDeltaIP.PairRepair
