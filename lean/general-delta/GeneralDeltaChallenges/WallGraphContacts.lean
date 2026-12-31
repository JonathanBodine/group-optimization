import GeneralDeltaChallenges.WallGraphSector
import GeneralDeltaChallenges.TrackMobile

/-! # Clique models with separate connecting sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

variable {p : ℕ}

abbrev Requests (p : ℕ) := Fin p × Fin p

def part (i : Requests p) (s : Bool) := if s then i.2 else i.1

def Contacts (a b : M → V) (Z : Set V) (L R : Set V) :=
  Tied a b Set.univ Z ∧ (Z ∩ L).Nonempty ∧ (Z ∩ R).Nonempty

def JoinClique : Prop :=
  ∀ {M V : Type} (a b : M → V) (p : ℕ)
    (A : Fin p → Set V) (B : Requests p → Set V),
    (∀ i, Tied a b Set.univ (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
    (∀ i, Contacts a b (B i) (A i.1) (A i.2)) →
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i j, i.1 ≠ j → i.2 ≠ j → Disjoint (B i) (A j)) →
      HasMinor (graph a b) (Clique.gradient p)

def SplitContact : Prop :=
  ∀ {M V : Type} (a b : M → V) (Z L R : Set V), Disjoint L R → Contacts a b Z L R →
    ∃ S ⊆ Z, Tied a b Set.univ S ∧ (S ∩ L).Nonempty ∧ Disjoint S R ∧
      BoxGrid.Bridge a b S R

end GroupOptimization.GeneralDeltaIP.WallGraph
