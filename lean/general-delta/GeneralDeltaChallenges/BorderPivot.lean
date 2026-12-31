import GeneralDeltaChallenges.BorderWidth

/-! # Changing pins in the terminal chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def exchange (D : Set I) (p : R → I) (q : C → I) := (D \ Set.range p) ∪ Set.range q

def Enter : Prop :=
  ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
    (U : Space I) (A D B : Set I) (v : I → Bits I)
    (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
    Frame U A D B v → Injective p → Injective q →
    obstruction (pick (present A D B v) p q) →
    let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
    sees U (D' ∪ B)

def Cancel : Prop :=
  ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
    (U : Space I) (A D B : Set I) (v : I → Bits I)
    (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
    Frame U A D B v → Injective p → Injective q →
    obstruction (pick (present A D B v) p q) →
    let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
    ∀ i ∈ B, ∃ y ∈ center U D', ∀ j ∈ A, y j = v i j

def KeepOutput : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D B P : Set I) (v : I → Bits I),
    Frame U A D B v → sees U (P ∪ B) →
    (∀ i ∈ B, ∃ y ∈ center U P, ∀ j ∈ A, y j = v i j) →
    response U P A = response U D A

def PresentValid : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
    uniqueOn U A Aᶜ D → Frame U A D B v → valid (present A D B v)

def UniqueFromChart : Prop := Bounded → UniqueWidth

end GroupOptimization.GeneralDeltaIP.Border
