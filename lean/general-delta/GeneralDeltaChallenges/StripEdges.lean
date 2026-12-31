import GeneralDeltaChallenges.StripClear

/-! # Visible graph edges in a cleared strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

open WallGraph Clique Traversal

def WidthRead : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (D : Set I) (p : J → I),
    Injective p → Set.range p ⊆ D → linearWidth (copies U p) ≤ linearWidth (project U D)

def visible (U : Space I) (R : Set I) (a b : E → J) :=
  ∃ p : E → I, Injective p ∧ Set.range p ⊆ R ∧ copies U p = graph a b

def FewCrossings : Prop :=
  ∀ {I E J : Type} [Fintype I] [Fintype E] [Fintype J] (U : Space I)
    (S H V P : Set I) (w : ℕ) (a b : E → J) (L K : Set (Set J)),
    linearWidth (clear U S H V P) ≤ w →
    visible (center U (H ∩ P)) (leftOver H V P) a b →
    Mesh a b L K → 2*w+2 ≤ L.ncard → K.ncard ≤ w+1

end GroupOptimization.GeneralDeltaIP.Strip
