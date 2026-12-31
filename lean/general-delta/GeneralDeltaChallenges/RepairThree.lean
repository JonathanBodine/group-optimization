import GeneralDeltaChallenges.RepairChart

/-! # Three disjoint output lists on a section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def lists (U : Space I) (O : Set I) (B : Fin 3 → Set I) :=
  Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ ∀ i, B i ⊆ O ∧ sees U (B i)

def Three (U : Space I) (O : Set I) := ∃ B, lists U O B

def Limit (U : Space I) (O : Set I) (n : ℕ) :=
  ∀ L, Section U L → Three L O → finrank (ZMod 2) L ≤ n

def rankAt (U : Space I) (O : Set I) (m : ℕ) (s : ℕ) :=
  ∃ L, Section U L ∧ Three L O ∧ Large L O m ∧ finrank (ZMod 2) L = s

def RankLimit (U : Space I) (O : Set I) (m s : ℕ) :=
  rankAt U O m s ∧ ∀ r, rankAt U O m r → r ≤ s

def ThreeCharts : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I), Three U O →
    ∃ B : Fin 3 → Set I, lists U O B ∧ (∀ i, chart U (B i)) ∧
      (⋃ i, B i).ncard ≤ 3 * finrank (ZMod 2) U

def WideThree : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O A : Set I),
    Large U O (A.ncard + 2 * finrank (ZMod 2) U) → Three U (O \ A)

def ThreeLarge : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I), Three U O → Large U O 2

def MaximumExists : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O : Set I) (m : ℕ), ∃ s, RankLimit U O m s

def Increase : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (n a : ℕ),
    U ≤ V → finrank (ZMod 2) V ≤ finrank (ZMod 2) U + a → Limit U O n → Limit V O (n+a)

end GroupOptimization.GeneralDeltaIP.PairRepair
