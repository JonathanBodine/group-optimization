import GeneralDeltaChallenges.CylinderTest
import GeneralDeltaChallenges.LinkagePrepare

/-! # Replaying the experiment after strip contractions and deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def kept (A B P : Set E) (u : F → E) :=
  Injective u ∧ (Set.range u)ᶜ ⊆ (A ∩ P) ∪ (B \ P)

def actual (T : Relations.Rel E M) (A P : Set E) (u : F → E) :=
  retain u (center T (Sum.inl '' (A ∩ P)))

def Reindex : Prop :=
  ∀ {E F M N J : Type} (T : Relations.Rel E M) (v : M → N)
    (D A B P : Set E) (q : J → E) (u : F → E), Injective q →
    Disjoint (Set.range q) (A ∪ B) → kept A B P u →
    ∃ j : J → F, Injective j ∧ u ∘ j = q ∧
      observe (restrictTo v T) (finalPins D A B P)ᶜ q =
        observe (restrictTo v (actual T A P u)) (u ⁻¹' (finalPins D A B P)ᶜ) j

def Vertex : Prop :=
  ∀ {E F M N J : Type} [Fintype E] [Fintype M] [Fintype F] [Fintype N] [Fintype J]
    (T : Relations.Rel E M) (v : M → N) (D A B P : Set E) (q : J → E)
    (u : F → E) (e : ℕ), Injective q →
    Disjoint (Set.range q) (A ∪ B) → kept A B P u →
    repair (dual (actual T A P u)) e →
    repair (dual (observe (restrictTo v T) (finalPins D A B P)ᶜ q)) e

def Both : Prop :=
  ∀ {E F J : Type} [Fintype E] [Fintype F] [Fintype J] {m n : ℕ}
    (T : Relations.Rel E (Fin (n+1))) (i : Fin (m+1) ↪o Fin (n+1))
    (v : Fin (n+1) → Fin (m+1)) (D A B P : Set E) (q : J → E)
    (u : F → E) (e : ℕ), groups i v → Injective q →
    Disjoint (Set.range q) (A ∪ B) → kept A B P u →
    within (actual T A P u) e →
    within (observe (restrictTo v T) (finalPins D A B P)ᶜ q) e

end GroupOptimization.GeneralDeltaIP.ReturnTest
