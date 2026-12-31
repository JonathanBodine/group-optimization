import GeneralDeltaChallenges.CompassRoute
import GeneralDeltaChallenges.PatchworkTable

/-! # Protecting a projection by changing the full space by at most one dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

def Protected (U : Space E) (S B : Set E) :=
  ∀ x ∈ U, (∀ j ∈ B, x j = 0) → S.indicator x ∈ U

def Edit : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S B : Set E), B ⊆ S →
    (∀ x ∈ U, ∀ y ∈ U, (∀ j ∈ B, x j = 0) → (∀ j ∈ B, y j = 0) →
      S.indicator x ∈ U ∨ S.indicator y ∈ U ∨ S.indicator (x + y) ∈ U) →
    ∃ Z, U ≤ Z ∧ distance U Z ≤ 1 ∧ project Z S = project U S ∧ Protected Z S B

def Protects : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S B : Set E), B ⊆ S → Protected U S B →
    ∀ A : Set S, Disjoint A (Subtype.val ⁻¹' B) →
      Keeps (project U S) U Subtype.val A

def Relabel : Prop :=
  ∀ {E I F : Type} [Fintype E] [Fintype I] [Fintype F] (U : Space I) (Z : Space E) (e : E ≃ I)
    (R : Space F) (i : F → E) (A : Set F) (b : ℕ),
    distance (copies U e) Z ≤ b → Keeps R Z i A → Compass.Nearby U R (e ∘ i) A b

end GroupOptimization.GeneralDeltaIP.Fringe
