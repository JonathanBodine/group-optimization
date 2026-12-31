import GeneralDeltaChallenges.CliqueFold

/-! # The incidence graph on the retained public vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M C : Type} {n : ℕ} {T : C → Set M} {B : Set (M ⊕ C)} {Y : Set M}

def trimPart (T : C → Set M) (B : Set (M ⊕ C)) :=
  B ∩ {x | Sum.elim (fun _ ↦ True) (fun i ↦ (inners T (publicPart B) i).Nonempty) x}

def InnerClosure : Prop :=
  ∀ {M C : Type} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C)),
    B ⊆ retained Y → Closed (stars T) (retained Y) B →
    Closed (stars T) (retained Y) (trimPart T B) ∧
    ∀ x ∈ trimPart T B, ∀ y ∈ trimPart T B, ∀ a, (stars T).adj x y a →
      (stars (inners T (publicPart B))).adj x y a

def InnerModel : Prop :=
  ∀ {M C : Type} {n : ℕ} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C))
    (L : Fin n → Set (M ⊕ C)), B ⊆ retained Y → Closed (stars T) (retained Y) B →
    Full (stars T) L → (∀ i, L i ⊆ B) → (∀ i, ∃ x, Sum.inl x ∈ L i) →
    Full (stars (inners T (publicPart B))) (fun i ↦ L i ∩ trimPart T B)

def NestedClosure : Prop :=
  ∀ {M C : Type} (T : C → Set M) (Y Z : Set M) (B D : Set (M ⊕ C)),
    B ⊆ retained Y → Closed (stars T) (retained Y) B →
    Closed (stars (inners T (publicPart B))) (retained Z) D →
    Closed (stars T) (retained (Y ∪ Z)) (trimPart T B ∩ D)

end GroupOptimization.GeneralDeltaIP.Clique
