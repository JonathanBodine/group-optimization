import GeneralDeltaChallenges.RepairExchange

/-! # Counting and clearing exceptional pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def excSet (W : Space I) (D O : Set I) (B : Fin 3 → Set I) :=
  { d | d ∈ D ∧ ∃ x, release W D d x ∧ Exceptional (center W D) O B x }

def ClearPins : Prop :=
  ∀ {I : Type} [Fintype I] (W : Space I) (D O : Set I) (B : Fin 3 → Set I),
    onto W D → ∀ x ∈ W, zeroOn (excSet W D O B) x →
    agrees (center W D) (O \ ⋃ i, B i) x

def CountPatterns : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : Set I) (L : Set J) (x : J → Bits I),
    (∀ i ∈ L, ∀ j ∈ L, (∀ a ∈ A, x i a = x j a) → i = j) → L.ncard ≤ 2^A.ncard

def FewExceptional : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → sees U K → let W := center U H
    let Y := center W D
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
    (excSet W D O B).ncard ≤ 2^(⋃ i, B i).ncard

def markRank (u : ℕ) := 3*u + 2^(3*u) + u

def MarkRankBound : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → sees U K →
    finrank (ZMod 2) (project (center U H) O) ≤ markRank u

end GroupOptimization.GeneralDeltaIP.PairRepair
