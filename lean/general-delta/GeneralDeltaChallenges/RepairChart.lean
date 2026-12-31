import GeneralDeltaChallenges.Relations

/-! # Free lists and detecting lists of binary coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def zeroOn (A : Set I) (x : Bits I) := ∀ i ∈ A, x i = 0

def sees (U : Space I) (A : Set I) := ∀ x ∈ U, zeroOn A x → x = 0

def onto (U : Space I) (A : Set I) :=
  ∀ y : Bits I, ∃ x ∈ U, ∀ i ∈ A, x i = y i

def chart (U : Space I) (A : Set I) := sees U A ∧ onto U A

def size (O : Set I) (x : Bits I) := (support x ∩ O).ncard

def Large (U : Space I) (O : Set I) (m : ℕ) :=
  ∀ x ∈ U, x ≠ 0 → m < size O x

def RankRules : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
    let r := finrank (ZMod 2) (project U A)
    (sees U A ↔ r = finrank (ZMod 2) U) ∧ (onto U A ↔ r = A.ncard) ∧
      r + finrank (ZMod 2) (center U A) = finrank (ZMod 2) U

def ThinList : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A B : Set I),
    onto U A → sees U (A ∪ B) → ∃ C ⊆ B, Disjoint A C ∧ chart U (A ∪ C)

def ChartOn : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), sees U A →
    ∃ C ⊆ A, chart U C ∧ C.ncard = finrank (ZMod 2) U

def OnUnits : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
    onto U A ↔ ∀ i ∈ A, ∃ x ∈ U, ∀ j ∈ A, x j = if j = i then 1 else 0

def UnitElementary : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I), chart U A →
    ∀ i ∈ A, ∀ x ∈ U, (∀ j ∈ A, x j = if j = i then 1 else 0) → Pair.Elementary U x

def SectionRank : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
    finrank (ZMod 2) U ≤ finrank (ZMod 2) (center U A) + A.ncard

end GroupOptimization.GeneralDeltaIP.PairRepair
