import GeneralDeltaChallenges.RepairInterval

/-! # Lifting the witness through its projection kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def LiftSplit : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (K H : Set I),
    Lift U K V → H ⊆ K →
    center U H = center U K ⊔ center V H ∧
    finrank (ZMod 2) (center U H) =
      finrank (ZMod 2) (center U K) + finrank (ZMod 2) (center V H)

def CombineLists : Prop :=
  ∀ {I : Type} [Fintype I] (L W : Space I) (O D : Set I),
    Three L (O \ live W) → Three (center W D) O →
    Three (center (L ⊔ W) D) O

def RecoverWitness : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (O K H D : Set I) (u : ℕ),
    Lift U K V → FewPins V O K u H D →
    Large (center U K) O ((live (center V H) ∩ O).ncard +
      2 * finrank (ZMod 2) (center U K)) →
    rankAt U O 0 (u + finrank (ZMod 2) (center U K))

def LongStep : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (n : ℕ), Limit U O n →
    ∀ x, Pair.Elementary U x → longBound n < size O x →
    ∃ V ≤ U, ∃ s, 0 < s ∧ s ≤ n ∧ finrank (ZMod 2) U = finrank (ZMod 2) V + s ∧
      Limit V O (n-s)

end GroupOptimization.GeneralDeltaIP.PairRepair
