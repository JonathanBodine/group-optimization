import GeneralDeltaChallenges.QuotientRank

/-! # Passive coordinates and disjoint sets of marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BlockWidth

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Mark Grid

variable {E M C : Type} {U : Space E} {V : Space M} {t : E → C} {s : M → C}
    {A B : Set M} {X Y : Set C} {b w : ℕ}

def Forces (s : M → C) (V : Space M) (A : Set M) :=
  {c | ∃ z ∈ V, support z ⊆ A ∧ c ∈ s '' support z}

def Consistent (s : M → C) (V : Space M) :=
  ∀ A B, Disjoint A B → Disjoint (Forces s V A) (Forces s V B)

def Triangles : Prop :=
  ∀ {M C : Type} (s : M → C) (V : Space M),
    (∀ c, Shape V (fiber s c)) → Consistent s V

def Round : Prop :=
  ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M), Consistent s V →
    ∀ A : Set M, cutOrder V (s ⁻¹' Forces s V A) ≤ cutOrder V A

def Passive : Prop :=
  ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M) (A : Set M) (X : Set C),
    Disjoint X (Forces s V A) → rk V (A ∩ s ⁻¹' X) ≤ cutOrder V A

def Extra : Prop :=
  ∀ {M C : Type} [Fintype M] (s : M → C) (V : Space M), Consistent s V →
    ∀ (A B : Set M) (X : Set C), X ⊆ Forces s V (A ∪ B) →
    Disjoint X (Forces s V A) → Disjoint X (Forces s V B) →
    rk V (s ⁻¹' X) ≤ cutOrder V A + cutOrder V B + cutOrder V (A ∪ B)

end GroupOptimization.GeneralDeltaIP.BlockWidth
