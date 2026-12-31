import GeneralDeltaChallenges.RouteCut

/-! # Unions of small enclosures in a graph with a model -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

def Low (G : Net V) (C : I → Set V) (Z : Set V) (r : ℕ) :=
  ∃ A B, Encloses G C Z A B ∧ (A ∩ B).ncard ≤ r

def Least (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Encloses G C Z A B ∧ ∀ X Y, Encloses G C Z X Y → (A ∩ B).ncard ≤ (X ∩ Y).ncard

def HitBound : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z A B : Set V), Full G C → Encloses G C Z A B →
    {i | ¬ Disjoint (C i) A}.ncard ≤ (A ∩ B).ncard

def Corner : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z T A B X Y : Set V), Full G C → Encloses G C Z A B → Encloses G C T X Y →
    (A ∩ B).ncard + (X ∩ Y).ncard < Fintype.card I →
      Encloses G C (Z ∪ T) (A ∪ X) (B ∩ Y) ∧
      Encloses G C (Z ∩ T) (A ∩ X) (B ∪ Y) ∧
      ((A ∪ X) ∩ (B ∩ Y)).ncard + ((A ∩ X) ∩ (B ∪ Y)).ncard =
        (A ∩ B).ncard + (X ∩ Y).ncard

def LowUnion : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z T : Set V) (r s : ℕ), Full G C → Low G C Z r → Low G C T s →
    r+s < Fintype.card I → Low G C (Z ∪ T) (r+s)

def Largest : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z : Set V) (r : ℕ), Full G C → Low G C Z r → 2*r < Fintype.card I →
    ∃ A B, Least G C Z A B ∧ (A ∩ B).ncard ≤ r ∧
      ∀ X Y, Least G C Z X Y → X ⊆ A

def ExtendFree : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z T : Set V), Full G C → Free G C Z → 2*Z.ncard < Fintype.card I →
    ¬ Low G C T Z.ncard → ∃ x ∈ T, x ∉ Z ∧ Free G C (insert x Z)

end GroupOptimization.GeneralDeltaIP.Routing
