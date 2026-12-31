import GeneralDeltaChallenges.RepairPredict

/-! # Reading a section in identity coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def IdentityRows (U : Space I) (D : Set I) (f : I → Bits I) :=
  chart U D ∧ ∀ i ∈ D, release U D i (f i)

def RowsSection : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
    IdentityRows U D f → ∀ R ⊆ D, rows f R = center U (D \ R) ∧ Square f R R

def BoundMarkTwin : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O D : Set I) (f : I → Bits I) (n : ℕ),
    IdentityRows U D f → D ⊆ O → Limit U O n →
    ∀ R A B, Twin f D (O \ D) R A B → R.ncard ≤ n

def col (f : I → Bits I) (i : I) : Bits I := fun j ↦ f j i

def ColumnTest : Prop :=
  ∀ {I : Type} [Fintype I] (f : I → Bits I) (R A : Set I),
    Square (col f) R A → sees (rows f A) R

def RowsLinear : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
    IdentityRows U D f → ∀ S ⊆ D, ∀ x ∈ rows f S, ∀ i, x i = ∑ j : S, x j.val * f j.val i

def RowsApart : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (D : Set I) (f : I → Bits I),
    IdentityRows U D f → ∀ A ⊆ D, ∀ B ⊆ D, Disjoint A B →
    ∀ R, Square (col f) R A → sees (center (rows f (A ∪ B)) R) B

end GroupOptimization.GeneralDeltaIP.PairRepair
