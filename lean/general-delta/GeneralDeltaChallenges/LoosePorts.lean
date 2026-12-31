import GeneralDeltaChallenges.RegularPaths

/-! # Rounding requests with more potential terminals than paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U : Type}

/-- A supported bijection may miss different allowed terminals on
the two sides. -/
def PartialCover (E : U → U → Prop) (A X Y : Finset U) : Prop :=
  ∃ σ : U → U, Set.BijOn σ (A \ X) (A \ Y) ∧ ∀ x ∈ A \ X, E x (σ x)

def AlignHoles : Prop :=
  ∀ {U : Type} (E : U → U → Prop), (∀ ⦃x y⦄, E x y → E y x) →
    ∀ A X Y : Finset U, X ⊆ A → Y ⊆ A → PartialCover E A X Y →
      ∃ Z ⊆ X ∪ Y, X.card ≤ Z.card ∧ Covers E (A \ Z)

def LooseCover : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph (State V)) (S : Finset (State V)) (n : ℕ),
    Sheet S → Joins D S (S.image mate) n →
      ∃ X Y : Finset (State V), X ⊆ S.image mate ∧ Y ⊆ S.image mate ∧
        n ≤ X.card ∧ PartialCover (Edge D) univ X Y

def LooseLinkage : Prop :=
  ∀ {V I : Type} [Fintype V] (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    ∀ p, (lift (Set.range f)).Pack univ p → ∀ S n, Sheet S →
      Joins D S (S.image mate) n →
        ∃ T ⊆ S, n ≤ T.card ∧ Routes D T p

end GroupOptimization.GeneralDeltaIP.Flow
