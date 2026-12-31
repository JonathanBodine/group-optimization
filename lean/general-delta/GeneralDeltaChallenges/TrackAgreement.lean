import GeneralDeltaChallenges.TrackRefinement

/-! # Simultaneous cuts for all pairs of lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def Agreement : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    (∀ a b, ∃ X ⊆ H a, ∃ Y ⊆ H b,
      Cuts (L.gap a ∘ (Subtype.val : shared L a b → C)) (L.gap b ∘ Subtype.val) X Y) →
    compatible M

def CompatibleRefinement : Prop :=
  ∀ h : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype C] [Fintype S] [Fintype T] [Fintype K]
    {A : Chart R C S T} {n : ℕ} (L : Plan A K n), valid A →
    Fintype.card S ≤ h → Fintype.card T ≤ h → tight L →
    ∃ H : K → Set (Fin (n+1)), (∀ a, (H a).ncard ≤ Fintype.card K * r) ∧
      ∀ {J : Type} (M : Plan A J n) (g : J → K), Refines L M g H → compatible M

def Prepare : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
    ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n),
      Fintype.card K ≤ k ∧ tight L ∧ compatible L

end GroupOptimization.GeneralDeltaIP.Track
