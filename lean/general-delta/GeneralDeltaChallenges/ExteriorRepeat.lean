import GeneralDeltaChallenges.ExteriorGroup

/-! # Repeated observations and bounded sets of distinct rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def representatives (f : J → Bits I) (q : L → J) :=
  Injective q ∧ Set.range (f ∘ q) = Set.range f

def DistinctRows : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : J → Bits I),
    ∃ R : Set J, R.ncard ≤ 2 ^ Fintype.card I ∧ representatives f (fun j : R ↦ j.val)

def RepeatSparse : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I)
    (g : L → Bits I) (k : ℕ), Set.range f ⊆ Set.range g →
    editRows g Set.univ k → editRows f Set.univ k

def RepeatLaminar : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I)
    (g : L → Bits I) (k : ℕ), Set.range f ⊆ Set.range g →
    laminarCost g Set.univ k → laminarCost f Set.univ k

def RepeatGood : Prop :=
  ∀ {J L : Type} [Fintype J] [Fintype L] {n : ℕ} (f : J → Bits (Fin (n+1))) (q : L → J)
    (k : ℕ), representatives f q → CyclicTest.good (f ∘ q) k → CyclicTest.good f k

end GroupOptimization.GeneralDeltaIP.Exterior
