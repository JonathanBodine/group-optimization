import GeneralDeltaChallenges.WallGraphZone
import GeneralDeltaChallenges.WallRegionRoute

/-! # Two disjoint regions before dealing with the fringe -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

def Carries (Q : Geometry) [Fintype V] (a b : M → V) (D A P : Set V) (r : ℕ) :=
  ∃ (K : Type) (_ : Fintype K) (j : K → M), Injective j ∧
    (∀ k, hit a b A (j k) ∧ a (j k) ∈ A ∪ D ∧ b (j k) ∈ A ∪ D) ∧
    (∀ e, hit a b (A \ P) e → e ∈ Set.range j) ∧
    Q (vertex A ∘ a ∘ j) (vertex A ∘ b ∘ j) none (some '' ((Subtype.val : A → V) ⁻¹' P)) r

def Flat (Q : Geometry) :=
  ∀ p, ∃ h : ℕ, ∀ r, ∃ w, ∀ {M V : Type} [Fintype M] [Fintype V]
    (a b : M → V) (X : Set M),
    Live (graph a b) → DeviceClique.Lacks p (graph a b) → w < branchWidth (project (graph a b) X) →
    ∃ (D : Set V) (A P : Fin 2 → Set V), D.ncard ≤ h ∧ Disjoint (A 0) (A 1) ∧
      ∀ i, Zone a b X D (A i) (P i) ∧ Carries (@Q) a b D (A i) (P i) r

def Select : Prop :=
  ∀ Q : Geometry, ∀ {M V : Type} [Fintype M] [Fintype V] (a b : M → V)
    (X F : Set M) (D A P : Set V) (h r : ℕ),
    Zone a b X D A P → Carries (@Q) a b D A P r → D.ncard ≤ h →
      Disjoint A (vertices a b Fᶜ) → Selected (@Q) (graph a b) F h r

def Choose : Prop :=
  ∀ Q : Geometry, Flat (@Q) → WallRegion.Search (@Q)

def Route : Prop :=
  ∀ Q : Geometry, Flat (@Q) → Wall.Finish (@Displayed (@Q)) → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.WallGraph
