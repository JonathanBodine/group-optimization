import GeneralDeltaChallenges.SquareTestRank

/-! # Opposite entries in three disjoint pairs of columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Pairs (I : Type) := Fin 3 → Bool → I

def witness (v : Bits I) (c : I → C) (p : Pairs I) :=
  Injective (uncurry p) ∧ ∀ a, c (p a false) = c (p a true) ∧ v (p a false) ≠ v (p a true)

def Majority : Prop :=
  ∀ {I C : Type} [Fintype I] (v : Bits I) (c : I → C),
    (∀ y : Bits C, 2 < wt (v - y ∘ c)) → ∃ p, witness v c p

def Pick : Prop :=
  ∀ {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
    (f : J → Bits I) (c : I → C), ¬editRows f Set.univ (Fintype.card C) →
    ∃ j p, witness (f j) c p

end GroupOptimization.GeneralDeltaIP.Records
